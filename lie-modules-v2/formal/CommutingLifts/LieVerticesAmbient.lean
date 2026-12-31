module
public import CommutingLifts.LieVerticesLinesOfEnd

/-!
# Changing the ambient group in a Brauer test and choosing a single source
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A B X : Type} [Group G] [Fintype G] {P : Subgroup G}
    [Ring A] [MulSemiringAction G A] [Ring B] [MulSemiringAction P B]

omit [Fintype G] in
/-- Extension by zero along an equivariant injection of P-sets. -/
theorem extend_small {T : Type} [Fintype T] [MulAction G T] [Fintype X] [MulAction P X]
    (j : X → T) (hj : Function.Injective j) (hg : ∀ (p : P) x, j (p • x) = p • j x)
    {f : X → A} (hf : Family P f) (h0 : ∀ i ∈ fixedPoints P X, f i = 0) :
    Small P (∑ x, f x) := by
  let u := Function.extend j f (0 : T → A)
  have hu (x : X) : u (j x) = f x := hj.extend_apply _ _ _
  have hn (z : T) (hz : z ∉ Set.range j) : u z = 0 := by
    unfold u Function.extend
    exact dite_eq_right hz
  refine ⟨T, inferInstance, inferInstance, u, ?_, ?_,
    (Fintype.sum_of_injective j hj f u hn (fun x => (hu x).symm)).symm⟩
  · intro p z
    by_cases hz : z ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hz
      rw [← hg, hu, hu, hf]
    · have hz' : p • z ∉ Set.range j := by
        rintro ⟨x,hx⟩
        exact hz ⟨p⁻¹ • x, by rw [hg, hx, inv_smul_smul]⟩
      rw [hn _ hz', hn _ hz, smul_zero]
  · intro z h
    by_cases hz : z ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hz
      rw [hu]
      exact h0 _ (fun p => hj ((hg p x).trans (h p)))
    · exact hn z hz

/-- Embed every finite P-set in a finite G-set by recording its orbit map on P. -/
theorem ambient_small [Fintype X] [MulAction P X]
    {f : X → A} (hf : Family P f) (h0 : ∀ i ∈ fixedPoints P X, f i = 0) :
    Small P (∑ x, f x) := by
  let shift : MulAction G (G → Option X) :=
    { smul := fun g v h => v (h * g)
      one_smul := fun v => funext fun h => congrArg v (mul_one h)
      mul_smul := fun g h v => funext fun k => congrArg v (mul_assoc k g h).symm }
  let j (x : X) (g : G) := if h : g ∈ P then some ((⟨g,h⟩ : P) • x) else none
  apply extend_small j _ _ hf h0
  · intro x y h
    have hx (z : X) : j z 1 = some z := by
      rw [show j z 1 = some ((1 : P) • z) from dite_eq_left (P.one_mem), one_smul]
    exact Option.some.inj ((hx x).symm.trans ((congrFun h 1).trans (hx y)))
  · intro p x
    funext g
    change j (p • x) g = j x (g * p.val)
    by_cases h : g ∈ P
    · simp only [j, dite_eq_left h, dite_eq_left (P.mul_mem h p.property)]
      exact congrArg some (mul_smul (⟨g,h⟩ : P) p x).symm
    · have h' : g * p.val ∉ P := by
        intro hgp
        exact h (by simpa using P.mul_mem hgp (P.inv_mem p.property))
      simp only [j, dite_eq_right h, dite_eq_right h']

/-- The comparison is deliberately allowed to change the underlying realization. -/
theorem move_small (φ : B ≃+* A) (hn : ∀ (p : P) b, φ (p • b) = p.val • φ b)
    {b : B} (hb : Small (⊤ : Subgroup P) b) : Small P (φ b) := by
  obtain ⟨X, iX, aX, f, hf, h0, rfl⟩ := hb
  rw [map_sum]
  refine ambient_small (X := X) (f := fun x => φ (f x)) ?_ ?_
  · intro p x
    change φ (f (p • x)) = p.val • φ (f x)
    exact (congrArg φ (hf (⟨p,Subgroup.mem_top _⟩ : (⊤ : Subgroup P)) x)).trans (hn p _)
  · intro i hi
    exact (congrArg φ (h0 i (fun p => hi p.val))).trans (map_zero φ)

def sendInvariant (φ : B ≃+* A) (hn : ∀ (p : P) b, φ (p • b) = p.val • φ b) :
    invariantRing P B →+* invariantRing P A where
  toFun b := ⟨φ b.val, fun p => (hn p _).symm.trans (congrArg φ (b.property p))⟩
  map_one' := Subtype.ext (map_one φ)
  map_zero' := Subtype.ext (map_zero φ)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)
  map_add' _ _ := Subtype.ext (map_add φ _ _)

/-- A single P-summand supports an identity transfer. Its vertex over P is P. -/
theorem select_source [Fintype P] [StablePowers A]
    (φ : B ≃+* A) (hn : ∀ (p : P) b, φ (p • b) = p.val • φ b)
    (h : Primitive (1 : invariantRing G A)) (hv : AtVertex P (1 : invariantRing G A))
    {ι : Type} [Fintype ι] (d : Actual.Decomposition (1 : invariantRing P B) ι) :
    ∃ i, AtVertex ⊤ (d.p i) ∧ ∃ u : invariantRing P A,
      transfer P (u * sendInvariant φ hn (d.p i)) = 1 := by
  obtain ⟨x, hx⟩ := hv.1
  let f := sendInvariant φ hn
  let t (i : ι) := transfer P (x * f (d.p i))
  have hs : ∑ i, t i = 1 := by
    have he : ∑ i, x * f (d.p i) = x := by rw [← mul_sum, ← map_sum, d.total, map_one, mul_one]
    apply Subtype.ext
    change (invariantRing G A).subtype (∑ i, t i) = _
    rw [map_sum]
    refine Eq.trans ?_ (congrArg Subtype.val hx)
    change ∑ i, ∑ q : G ⧸ P, rep q • (x * f (d.p i)).val = ∑ q : G ⧸ P, rep q • x.val
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [← Finset.smul_sum]
    exact congrArg (rep q • ·) (by
      have h' := congrArg (invariantRing P A).subtype he
      rw [map_sum] at h'
      exact h')
  obtain ⟨i, _, v, hvi⟩ := h.find_factor univ t (fun i => ⟨one_mul _, mul_one _⟩) hs
  let y := restrict P v * x
  have ht : transfer P (y * f (d.p i)) = 1 := by
    unfold y
    rw [mul_assoc, transfer_left]
    exact hvi
  refine ⟨i, (vertex_iff (d.prim i).idem).mpr ⟨Actual.relative_top _, ?_⟩, y, ht⟩
  intro hz
  have hm : Small (⊤ : Subgroup P) (d.p i).val :=
    br_zero.mp (congrArg Subtype.val hz)
  have hk : Small P (y * f (d.p i)).val := (move_small φ hn hm).left y
  have hv' := congrArg (localize P) ht
  apply hv.nonzero h.idem
  rw [← hv']
  apply Subtype.ext
  rw [localize_transfer, br_zero.mpr hk]
  exact sum_eq_zero fun _ _ => map_zero _

end LieVertices

end
end CommutingLifts
