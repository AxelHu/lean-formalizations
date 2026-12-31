module

public import CommutingLifts.LieVerticesHigherRetract

/-!
# Explicit coefficient maps for the subgroup of invertible index
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Transfer

open Norms

variable (ρ : Rep R G A) (P : Subgroup G)

def diagonal : A →ₗ[R] induced (Norms.sub ρ P) :=
  (insert ρ).codRestrict _ fun x h g => LinearMap.congr_fun (map_mul ρ h.val g) x

theorem diagonal_move : Equivariant ρ (act (Norms.sub ρ P)) (diagonal ρ P) :=
  fun g x => Subtype.ext (insert_move ρ g x)

def term (q : G ⧸ P) : induced (Norms.sub ρ P) →ₗ[R] A :=
  (ρ (rep q)).comp ((LinearMap.proj (rep q)⁻¹).comp (induced (Norms.sub ρ P)).subtype)

theorem term_mk (x : induced (Norms.sub ρ P)) (g : G) :
    term ρ P (g : G ⧸ P) x = ρ g (x.val g⁻¹) := by
  let b : P := ⟨_,LieVertices.difference g⟩
  have he : rep (g : G ⧸ P) = g * b.val := by simp [b]
  change ρ (rep (g : G ⧸ P)) (x.val (rep (g : G ⧸ P))⁻¹) = _
  rw [he,mul_inv_rev]
  have hx : x.val (b.val⁻¹ * g⁻¹) = ρ b.val⁻¹ (x.val g⁻¹) := x.property b⁻¹ _
  rw [hx,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right]

variable [Fintype G]

def total := ∑ q : G ⧸ P, term ρ P q

theorem total_move : Equivariant (act (Norms.sub ρ P)) ρ (total ρ P) := by
  intro g x
  rw [total,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,
    ← Equiv.sum_comp (MulAction.toPerm (β := G ⧸ P) g)]
  apply sum_congr rfl
  intro q _
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  change term ρ P ((g*b : G) : G ⧸ P) _ = _
  rw [term_mk,term_mk,map_mul,mul_apply_eq_comp]
  change ρ g (ρ b (x.val ((g*b)⁻¹*g))) = _
  rw [mul_inv_rev,inv_mul_cancel_right]

theorem scaled (x : A) : total ρ P (diagonal ρ P x) = (P.index : R) • x := by
  rw [total,LinearMap.sum_apply,P.index_eq_card,Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul,← card_univ,← sum_const]
  apply sum_congr rfl
  intro q _
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  rw [term_mk]
  change ρ b (ρ b⁻¹ x) = x
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

def retract (h : IsUnit (P.index : R)) (n : ℕ) :
    Retract R (GroupH ρ n) (GroupH (Norms.sub ρ P) n) :=
  (coefficientRetract _ _ (diagonal_move ρ P) (total_move ρ P) _ h
    (scaled ρ P) n).transport (Shapiro.iso n _)

end Transfer

end
end CommutingLifts.LieVertices.Higher
