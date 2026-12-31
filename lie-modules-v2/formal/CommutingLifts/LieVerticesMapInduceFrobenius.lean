module

public import CommutingLifts.LieVerticesMapInduceCoordinates

/-!
# Extending equivariant maps from the identity coset
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G A B : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {P : Subgroup G}
    (ρ : Representation R G A) (σ : Representation R P B) (u : B →ₗ[R] A)

def term (q : G ⧸ P) : induced σ →ₗ[R] A :=
  (ρ (rep q)).comp (u.comp (readAt σ q))

theorem term_mk (hu : u ∈ MapLift.hom σ (Norms.sub ρ P)) (x : induced σ) (g : G) :
    term ρ σ u (g : G ⧸ P) x = ρ g (u (x.val g⁻¹)) := by
  let c : P := ⟨_, LieVertices.difference g⟩
  have he : rep (g : G ⧸ P) = g * c.val := by simp [c]
  change ρ (rep (g : G ⧸ P)) (u (x.val (rep (g : G ⧸ P))⁻¹)) = _
  rw [he,mul_inv_rev]
  have hx : x.val (c.val⁻¹ * g⁻¹) = σ c⁻¹ (x.val g⁻¹) := x.property c⁻¹ _
  rw [hx,hu c⁻¹]
  change ρ (g*c.val) (ρ c.val⁻¹ (u (x.val g⁻¹))) = _
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right]

variable [Fintype G]

/-- Frobenius extension, with no division by the order of the subgroup. -/
def frob : induced σ →ₗ[R] A := ∑ q, term ρ σ u q

theorem frob_apply (x : induced σ) :
    frob ρ σ u x = ∑ q : G ⧸ P, ρ (rep q) (u (x.val (rep q)⁻¹)) := by
  rw [frob,LinearMap.sum_apply]
  rfl

theorem frob_move (hu : u ∈ MapLift.hom σ (Norms.sub ρ P)) :
    frob ρ σ u ∈ MapLift.hom (act σ) ρ := by
  intro g x
  rw [frob,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,
    ← Equiv.sum_comp (MulAction.toPerm (β := G ⧸ P) g)]
  apply sum_congr rfl
  intro q _
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  change term ρ σ u ((g*b : G) : G ⧸ P) _ = _
  rw [term_mk ρ σ u hu,term_mk ρ σ u hu,map_mul,mul_apply_eq_comp]
  change ρ g (ρ b (u (x.val ((g*b)⁻¹*g)))) = _
  rw [mul_inv_rev,inv_mul_cancel_right]

end
end CommutingLifts.LieVertices.MapInduce
