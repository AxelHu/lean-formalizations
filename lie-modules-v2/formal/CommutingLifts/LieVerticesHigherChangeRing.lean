module

public import CommutingLifts.LieVerticesHigherTorsion

/-!
# Normalized cochains commute with a change of coefficient ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R S G A M : Type} [CommRing R] [CommRing S] [Group G]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module S M] [Module R M]

namespace Standard

variable (ρ : Rep R G A) (σ : Rep S G M) (f : A →ₗ[R] M)
    (hf : ∀ g x, f (ρ g x) = σ g (f x))

include hf in
theorem change_erase (x : G → A) :
    erase σ (post f x) = post f (erase ρ x) := by
  funext g
  change f (x g.val) - σ g.val (f (x 1)) = f (x g.val - ρ g.val (x 1))
  rw [map_sub,hf]

include hf in
theorem change_shift (g : G) (x : Off G → A) :
    post f (shift ρ g x) = shift σ g (post f x) := by
  have he : post f (extend R x) = extend S (post f x) := by
    funext t
    by_cases h : t = 1 <;> simp [extend,h]
  change post f (erase ρ (coind R G A g (extend R x))) =
    erase σ (coind S G M g (extend S (post f x)))
  rw [← change_erase _ _ _ hf,← he]
  rfl

include hf in
theorem change_ring (n : ℕ) (x : ix G n → A) :
    diff S G n σ (post f x) = post f (diff R G n ρ x) := by
  induction n generalizing A M with
  | zero => exact (map_zero _).symm
  | succ n ih =>
    cases n with
    | zero =>
      exact funext fun t => congrFun (change_erase ρ σ f hf (diag R G (x t.1))) t.2
    | succ n =>
      rw [step,step]
      exact congrArg (flat S) (ih (shift ρ) (shift σ) (post f)
        (change_shift ρ σ f hf) (nest R x))

end Standard

end
end CommutingLifts.LieVertices.Higher
