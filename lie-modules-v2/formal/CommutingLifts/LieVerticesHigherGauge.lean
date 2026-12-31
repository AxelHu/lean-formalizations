module

public import CommutingLifts.LieVerticesHigherTwist

/-!
# Trivializing the twist on the regular representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B : Type} [CommRing R] [IsDomain R] [Group B] [Fintype B]

namespace Character

variable (χ : B →* Rˣ) (s : B)

def gauge : (B → R) ≃ₗ[R] (B → R) where
  toFun x b := (χ b : R) * x b
  invFun y b := (χ b⁻¹ : R) * y b
  left_inv x := by
    funext b
    change (χ b⁻¹ : R) * ((χ b : R) * x b) = x b
    rw [← mul_assoc,← Units.val_mul,← map_mul,inv_mul_cancel,map_one,Units.val_one,one_mul]
  right_inv y := by
    funext b
    change (χ b : R) * ((χ b⁻¹ : R) * y b) = y b
    rw [← mul_assoc,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,one_mul]
  map_add' x y := funext fun _ => mul_add _ _ _
  map_smul' r x := funext fun _ => mul_left_comm _ _ _

omit [IsDomain R] in
theorem gauge_aug (x : B → R) : weighted χ (gauge χ x) = aug x := by
  change ∑ b, (χ b⁻¹ : R) * ((χ b : R) * x b) = ∑ b, x b
  apply sum_congr rfl
  intro b _
  rw [← mul_assoc,← Units.val_mul,← map_mul,inv_mul_cancel,map_one,Units.val_one,one_mul]

def send : kernel R B →ₗ[R] (B → R) :=
  (gauge χ).toLinearMap.comp (kernel R B).subtype

omit [IsDomain R] in
theorem send_move : Equivariant (source χ) (coind R B R) (send χ) := by
  intro g x
  funext b
  change (χ b : R) * ((χ g : R) * x.val (b*g)) = (χ (b*g) : R) * x.val (b*g)
  rw [map_mul,Units.val_mul,mul_assoc]

omit [IsDomain R] in
theorem send_inj : Function.Injective (send χ) :=
  (gauge χ).injective.comp Subtype.val_injective

omit [IsDomain R] in
theorem send_exact (y : B → R) : weighted χ y = 0 ↔ ∃ x, send χ x = y := by
  constructor
  · intro hy
    obtain ⟨w,rfl⟩ := (gauge χ).surjective y
    rw [gauge_aug] at hy
    exact ⟨⟨w,hy⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact (gauge_aug χ x.val).trans x.property

variable (hn : χ s ≠ 1)

include hn in
theorem kills_constants {y : B → R} (h : Fixed (coind R B R) y) : weighted χ y = 0 := by
  rw [fixed_coind.mp h]
  change ∑ b, (χ b⁻¹ : R) * y 1 = 0
  have he : (∑ b, (χ b⁻¹ : R)) = ∑ b, (χ b : R) :=
    Equiv.sum_comp (Equiv.inv B) (fun b => (χ b : R))
  rw [← sum_mul,he,sum_zero χ s hn,zero_mul]

end Character

end
end CommutingLifts.LieVertices.Higher
