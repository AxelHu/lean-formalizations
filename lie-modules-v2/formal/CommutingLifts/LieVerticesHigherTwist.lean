module

public import CommutingLifts.LieVerticesHigherCharacter

/-!
# Twisting the augmentation sequence of the cyclic group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B : Type} [CommRing R] [IsDomain R] [Group B] [Fintype B]

namespace Character

variable (χ : B →* Rˣ) (s : B)

/-- The twisted action on the actual rank-one augmentation lattice. -/
def aug : (B → R) →ₗ[R] R where
  toFun x := ∑ b, x b
  map_add' _ _ := sum_add_distrib
  map_smul' r x := by simp [mul_sum]

abbrev kernel (R B : Type) [CommRing R] [Fintype B] :=
  LinearMap.ker (aug (R := R) (B := B))

def twisted : Rep R B (B → R) where
  toFun g := (χ g : R) • coind R B R g
  map_one' := by rw [map_one,map_one,Units.val_one,one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext b
    change (χ (g*h) : R) * x (b*(g*h)) = (χ g : R) * ((χ h : R) * x (b*g*h))
    rw [map_mul,Units.val_mul,mul_assoc,mul_assoc]

omit [IsDomain R] in
theorem aug_move : Equivariant (twisted χ) (line χ) aug := by
  intro g x
  change ∑ b, (χ g : R) * x (b*g) = (χ g : R) * ∑ b, x b
  rw [← mul_sum]
  exact congrArg ((χ g : R) * ·) (Equiv.sum_comp (Equiv.mulRight g) x)

def source : Rep R B (kernel R B) where
  toFun g := (twisted χ g).restrict (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [aug_move χ,hx,map_zero])
  map_one' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_one (twisted χ)) x.val)
  map_mul' g h := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (map_mul (twisted χ) g h) x.val)

def weighted : (B → R) →ₗ[R] R where
  toFun x := ∑ b, (χ b⁻¹ : R) * x b
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [IsDomain R] in
theorem weighted_move : Equivariant (coind R B R) (line χ) (weighted χ) := by
  intro g x
  change ∑ b, (χ b⁻¹ : R) * x (b*g) = (χ g : R) * ∑ b, (χ b⁻¹ : R) * x b
  rw [mul_sum,← Equiv.sum_comp (Equiv.mulRight g)
    (fun b => (χ g : R) * ((χ b⁻¹ : R) * x b))]
  apply sum_congr rfl
  intro b _
  simp only [Equiv.coe_mulRight,← mul_assoc,← Units.val_mul,← map_mul,
    mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

omit [IsDomain R] in
theorem weighted_onto : Function.Surjective (weighted χ) := by
  intro x
  refine ⟨fun b => if b = 1 then x else 0,?_⟩
  simp [weighted]

end Character

end
end CommutingLifts.LieVertices.Higher
