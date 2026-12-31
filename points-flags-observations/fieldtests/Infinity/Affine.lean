import Infinity.Projection

/-! # The obstruction from a common fixed point and the exterior spanning criterion -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity

section Affine

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

open MeasureTheory
variable {A : Type*} [MeasurableSpace A] {p : Measure A} {P : A → Basis I}

/-- Irreducible action on directions and no common affine fixed point.
The subspace and the point are chosen before the almost-sure quantifier. -/
structure AffineCore (p : Measure A) (P : A → Basis I) (t : I) : Prop where
  row : ∀ᵐ a ∂p, coord t ᵥ* (P a).val = coord t
  simple : ∀ S : Submodule ℝ (I → ℝ), S ≤ directions t →
    (∀ᵐ a ∂p, ∀ x ∈ S, (P a).val *ᵥ x ∈ S) → S = ⊥ ∨ S = directions t
  no_fix : ∀ x : I → ℝ, x t = 1 → ¬ ∀ᵐ a ∂p, (P a).val *ᵥ x = x

theorem AffineCore.points {Y : Type*} (h : AffineCore p P t)
    {z : Y → I → ℝ} (hz : ∀ y, z y t = 1) : FullOn p (fun a => (P a).val) z := by
  rintro S ⟨y,hy⟩ hs
  have he : ∀ᵐ a ∂p, ∀ x ∈ S ⊓ directions t, (P a).val *ᵥ x ∈ S ⊓ directions t := by
    filter_upwards [hs,h.row] with a ha hr
    intro x hx
    exact ⟨ha x hx.1,(read_row t _ hr x).trans hx.2⟩
  rcases h.simple _ inf_le_right he with h₁|h₂
  · exfalso
    apply h.no_fix (z y) (hz y)
    filter_upwards [hs,h.row] with a ha hr
    apply sub_eq_zero.mp
    exact (Submodule.eq_bot_iff _).mp h₁ _ ⟨S.sub_mem (ha _ hy) hy,by
      apply (mem_directions t _).mpr
      rw [Pi.sub_apply,read_row t _ hr,sub_self]⟩
  have hb : directions t ≤ S := by rw [← h₂]; exact inf_le_left
  apply top_unique
  intro x _
  have hx : x - x t • z y ∈ directions t := by simp [mem_directions,hz]
  exact (S.sub_mem_iff_left (S.smul_mem _ hy)).mp (hb hx)

end Affine

section Vanish

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

open MeasureTheory
variable {A : Type*} [MeasurableSpace A] {p : Measure A} {P : A → Basis I}

/-- An equivariant map from the homogenized space into the directions
vanishes on the directions. Otherwise its restriction is invertible,
and its kernel supplies a common affine fixed point. -/
theorem AffineCore.vanish (h : AffineCore p P t)
    (D : Module.End ℝ (I → ℝ)) (hd : ∀ x, D x ∈ directions t)
    (he : ∀ᵐ a ∂p, ∀ x, D ((P a).val *ᵥ x) = (P a).val *ᵥ D x) :
    ∀ x ∈ directions t, D x = 0 := by
  let H := directions t
  have hi : ∀ᵐ a ∂p, ∀ x ∈ LinearMap.ker D ⊓ H, (P a).val *ᵥ x ∈ LinearMap.ker D ⊓ H := by
    filter_upwards [he,h.row] with a ha hr
    intro x hx
    refine ⟨?_,(read_row t _ hr x).trans hx.2⟩
    change D _ = 0
    rw [ha,show D x = 0 from hx.1,mulVec_zero]
  rcases h.simple _ inf_le_right hi with h₁|h₂
  · have hu {x : I → ℝ} (hx : x ∈ H) (hx' : D x = 0) : x = 0 :=
      (Submodule.eq_bot_iff _).mp h₁ x ⟨hx',hx⟩
    let f : Module.End ℝ H := D.restrict (fun x _ => hd x)
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact hu (H.sub_mem x.property y.property) (by
        rw [map_sub,sub_eq_zero]
        exact congrArg Subtype.val hxy)
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hf ⟨_,hd (coord t)⟩
    let z := coord t - (x : I → ℝ)
    have hz : z t = 1 := by simp [z,at_coord,show (x : I → ℝ) t = 0 from x.property]
    have hz' : D z = 0 := by
      unfold z
      rw [map_sub,sub_eq_zero]
      exact (congrArg Subtype.val hx).symm
    exfalso
    apply h.no_fix z hz
    filter_upwards [he,h.row] with a ha hr
    apply sub_eq_zero.mp
    apply hu
    · rw [show H = directions t from rfl,mem_directions,Pi.sub_apply,read_row t _ hr,sub_self]
    rw [map_sub,ha,hz',mulVec_zero,sub_self]
  intro x hx
  have hh : x ∈ LinearMap.ker D ⊓ H := by rw [h₂]; exact hx
  exact hh.1

end Vanish

section Rigidity

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

open MeasureTheory
variable {A : Type*} [MeasurableSpace A] {p : Measure A} {P : A → Basis I}

def invariant (p : Measure A) (P : A → Basis I) (S : Submodule ℝ (Grade I n → ℝ)) :=
  ∀ᵐ a ∂p, ∀ v ∈ S, compound n (P a).val *ᵥ v ∈ S

theorem AffineCore.no_complement (h : AffineCore p P t) (hn : n < Fintype.card I)
    (hw : invariant p P W) {v : Grade I n → ℝ} (hv : v ∉ far n t) :
    ¬ IsCompl W (far n t) := by
  intro hc
  apply defect_nontrivial hc hn hv
  apply h.vanish _ (defect_into hc)
  filter_upwards [h.row,hw] with a ha hb
  exact defect_natural hc hc ha hb

/-- Simplicity of the two exterior factors. -/
structure Factors (p : Measure A) (P : A → Basis I) (t : I) (n : ℕ) : Prop where
  lower : ∀ S ≤ far n t, invariant p P S → S = ⊥ ∨ S = far n t
  upper : ∀ S ≥ far n t, invariant p P S → S = far n t ∨ S = ⊤

theorem AffineCore.whole (h : AffineCore p P t) (hf : Factors p P t n)
    (hn : n ≤ Fintype.card I) (hw : invariant p P W)
    {v : Grade I n → ℝ} (hv : v ∈ W) (hx : v ∉ far n t) : W = ⊤ := by
  have hs : invariant p P (W ⊔ far n t) := by
    filter_upwards [hw,h.row] with a ha hr
    intro z hz
    obtain ⟨x,hx',y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mulVec_add]
    exact Submodule.mem_sup.mpr ⟨_,ha _ hx',_,far_invariant hr hy,rfl⟩
  have hh : invariant p P (W ⊓ far n t) := by
    filter_upwards [hw,h.row] with a ha hr
    intro z hz
    exact ⟨ha z hz.1,far_invariant hr hz.2⟩
  have hu : W ⊔ far n t = ⊤ := by
    rcases hf.upper _ le_sup_right hs with he|he
    · apply False.elim (hx _)
      exact (show W ≤ far n t from le_sup_left.trans he.le) hv
    exact he
  have hl : far n t ≤ W := by
    rcases hn.eq_or_lt with he|he
    · intro x hxx
      rw [mem_far,split,full_axis he,one_mulVec] at hxx
      rw [hxx]
      exact W.zero_mem
    rcases hf.lower _ inf_le_right hh with ha|ha
    · exact False.elim (h.no_complement he hw hx ⟨disjoint_iff.mpr ha,codisjoint_iff.mpr hu⟩)
    exact ha.ge.trans inf_le_left
  rwa [sup_eq_left.mpr hl] at hu

end Rigidity

section Front

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

open MeasureTheory
variable {A : Type*} [MeasurableSpace A] {p : Measure A} {P : A → Basis I}

theorem selected {s : Grade I n} {i : I} (hi : i ∈ s.val) (y : I → ℝ) :
    jet n (coord i) y *ᵥ Pi.single s 1 = y i • Pi.single s (1:ℝ) := by
  have h : jet n (coord i) (coord i) *ᵥ Pi.single s 1 = Pi.single s (1:ℝ) := by
    rw [axis,mulVec_single_one]
    ext a
    by_cases ha : a = s
    · subst a
      simp [hi]
    simp [ha]
  conv_lhs => arg 2; rw [← h]
  rw [mulVec_mulVec,same_column,show y ⬝ᵥ coord i = y i by simp [coord],smul_mulVec,h]

theorem front {s : Grade I n} {i : I} (hi : i ∈ s.val) (F : Basis I)
    (ht : F.val t i = 1) : plucker F s ∉ far n t := by
  let x := F.val *ᵥ coord i
  have h : jet n x (coord t) *ᵥ plucker F s = plucker F s := by
    have he : (coord t ᵥ* F.val) i = 1 := by simpa [coord] using ht
    change jet n (F.val *ᵥ coord i) (coord t) *ᵥ (compound n F.val).col s = _
    rw [← mulVec_single_one,mulVec_mulVec,intertwine,← mulVec_mulVec,selected hi,
      he,one_smul,mulVec_single_one]
    rfl
  intro hz
  have h₀ := (mem_far t _).mp hz
  apply plucker_ne F s
  calc
    _ = jet n x (coord t) *ᵥ plucker F s := h.symm
    _ = jet n x (coord t) *ᵥ (split n t *ᵥ plucker F s) := by
      rw [mulVec_mulVec,split_right]
    _ = 0 := by rw [h₀,mulVec_zero]

theorem AffineCore.extends {Y : Type*} (h : AffineCore p P t) (hf : Factors p P t n)
    {s : Grade I n} {i : I} (hi : i ∈ s.val)
    (F : Y → Basis I) (ht : ∀ y, (F y).val t i = 1) :
    FullOn p (fun a => compound n (P a).val) (fun y => plucker (F y) s) := by
  rintro S ⟨y,hy⟩ hs
  have hn : n ≤ Fintype.card I := s.property.symm.le.trans (Finset.card_le_univ _)
  exact h.whole hf hn hs hy (front hi _ (ht y))

end Front

end LocalTest.Masked.Infinity
end
