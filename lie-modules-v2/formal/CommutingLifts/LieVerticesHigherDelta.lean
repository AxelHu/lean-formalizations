module

public import CommutingLifts.LieVerticesHigherShift

/-!
# The connecting cocycle and functoriality of coinduction
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def diag (R G : Type) [CommRing R] [Module R A] : A →ₗ[R] (G → A) where
  toFun x _ := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (ρ : Rep R G A)

def delta : A →ₗ[R] (Off G → A) := (erase ρ).comp (diag R G)

theorem fixed_coind {x : G → A} : Fixed (coind R G A) x ↔ x = diag R G (x 1) := by
  constructor
  · intro hx
    funext g
    change x g = x 1
    have he : x (1*g) = x 1 := congrFun (hx g) 1
    rwa [one_mul] at he
  · intro hx g
    rw [hx]
    rfl

theorem delta_fixed (x : A) : Fixed (shift ρ) (delta ρ x) :=
  fun g => erase_move ρ g (diag R G x)

theorem delta_zero (x : A) : delta ρ x = 0 ↔ Fixed ρ x := by
  constructor
  · intro h g
    exact congrFun (erase_kernel ρ (x := diag R G x) h) g
  · intro hx
    have he : diag R G x = insert ρ x := funext fun g => (hx g).symm
    rw [delta,LinearMap.comp_apply,he,erase_insert]

variable (σ : Rep R G M) (f : A →ₗ[R] M) (hf : Equivariant ρ σ f)

include hf in
theorem erase_post (x : G → A) : erase σ (post f x) = post f (erase ρ x) := by
  funext g
  change f (x g.val) - σ g.val (f (x 1)) = f (x g.val - ρ g.val (x 1))
  rw [map_sub,hf]

include hf in
theorem delta_post (x : A) : delta σ (f x) = post f (delta ρ x) :=
  erase_post ρ σ f hf (diag R G x)

include hf in
theorem post_move : Equivariant (shift ρ) (shift σ) (post f) := by
  intro g x
  have he : post f (extend R x) = extend R (post f x) := by
    funext t
    by_cases h : t = 1 <;> simp [extend,h]
  change post f (erase ρ (coind R G A g (extend R x))) =
    erase σ (coind R G M g (extend R (post f x)))
  rw [← erase_post _ _ _ hf,← he]
  rfl

end
end CommutingLifts.LieVertices.Higher
