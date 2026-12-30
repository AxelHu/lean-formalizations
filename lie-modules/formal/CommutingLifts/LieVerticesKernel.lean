module
public import CommutingLifts.LieVerticesCosets

/-!
# Proving exact vertex detection in the Brauer quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A] {P : Subgroup G}

variable {X : Type} [MulAction G X]

theorem translate_fixed {g : G} (h : g ∈ Subgroup.normalizer (P : Set G))
    {i : X} (hi : i ∈ fixedPoints P X) : g⁻¹ • i ∈ fixedPoints P X := by
  intro p
  let q : P := ⟨g * p.val * g⁻¹, (Subgroup.mem_normalizer_iff.mp h p).mp p.property⟩
  apply (toPerm (β := X) g).injective
  change g • (p.val • (g⁻¹ • i)) = g • (g⁻¹ • i)
  rw [smul_inv_smul, ← mul_smul, ← mul_smul]
  exact hi q

/-- Translate every coefficient, including its index. -/
def transport (f : X → A) (q : G ⧸ P) (i : X) := rep q • f ((rep q)⁻¹ • i)

theorem transport_mk {f : X → A} (h : Family P f) (g : G) (i : X) :
    transport f (g : G ⧸ P) i = g • f (g⁻¹ • i) := by
  let p : P := ⟨_, difference (P := P) g⟩
  have hrep : rep (g : G ⧸ P) = g * p.val := by simp [p]
  unfold transport
  rw [hrep, mul_inv_rev, mul_smul g p.val, mul_smul p.val⁻¹ g⁻¹]
  have heq : f (p.val⁻¹ • (g⁻¹ • i)) = p.val⁻¹ • f (g⁻¹ • i) := h p⁻¹ _
  rw [heq, smul_inv_smul]

theorem transport_family {f : X → A} (h : Family P f) :
    Family G (fun z : (G ⧸ P) × X => transport f z.1 z.2) := by
  intro g z
  obtain ⟨q, i⟩ := z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  change transport f ((g * a : G) : G ⧸ P) (g • i) = g • transport f _ i
  rw [transport_mk h, transport_mk h, mul_inv_rev, mul_smul a⁻¹ g⁻¹, inv_smul_smul, mul_smul]

theorem transport_sum [Fintype X] (f : X → A) (q : G ⧸ P) :
    ∑ i, transport f q i = rep q • ∑ i, f i := by
  rw [← Equiv.sum_comp (toPerm (β := X) (rep q)⁻¹) f, Finset.smul_sum]
  rfl

variable [Fintype G]

/-- Sum of traces from proper subgroups of conjugates of P. Orbits in
the support project to G/P but have no P-fixed point. -/
def Lower (P : Subgroup G) (e : invariantRing G A) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : MulAction G X) (w : (G ⧸ P) × X → A),
    Family G w ∧ (∀ z ∈ fixedPoints P ((G ⧸ P) × X), w z = 0) ∧
      ∑ z, w z = e.val

theorem Lower.zero_brauer {e : invariantRing G A} (he : Lower P e) :
    br P (restrict P e) = 0 := by
  obtain ⟨X, instX, actX, f, hf, h0, hsum⟩ := he
  exact br_zero.mpr ⟨_, _, _, f, hf.restrict P, h0, hsum⟩

theorem lower_of_zero {e : invariantRing G A} (h : Traced P e) (he : IsIdempotentElem e)
    (hb : br P (restrict P e) = 0) : Lower P e := by
  obtain ⟨x, hx⟩ := h
  have hy : Small P (restrict P e * x).val := (br_zero.mp hb).right x
  obtain ⟨X, instX, actX, f, hf, h0, hsum⟩ := hy
  refine ⟨X, instX, actX, _, transport_family hf, ?_, ?_⟩
  · rintro ⟨q, i⟩ hi
    have hq : q ∈ fixedPoints P (G ⧸ P) := fun p => congrArg Prod.fst (hi p)
    have hi' : i ∈ fixedPoints P X := fun p => congrArg Prod.snd (hi p)
    change rep q • f ((rep q)⁻¹ • i) = 0
    rw [h0 _ (translate_fixed (normal_rep ⟨q,hq⟩) hi'), smul_zero]
  · have ht : transfer P (restrict P e * x) = e := by
      rw [transfer_left, hx, he.eq]
    rw [Fintype.sum_prod_type]
    simp only [transport_sum, hsum]
    exact congrArg Subtype.val ht

/-- Exact transfer criterion, expressed without choosing double cosets. -/
theorem exact_vertex {e : invariantRing G A} (he : IsIdempotentElem e) (h : Traced P e) :
    ¬ Lower P e ↔ br P (restrict P e) ≠ 0 :=
  ⟨fun hl hb => hl (lower_of_zero h he hb), fun hb hl => hb hl.zero_brauer⟩

end LieVertices

end
end CommutingLifts
