module

public import CommutingLifts.LieVerticesHigherChangeRing
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Clearing one denominator simultaneously in a finite cochain
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Localize

variable (D : Submonoid R) (f : A →ₗ[R] M) [IsLocalizedModule D f]
    {I : Type} [Finite I]

theorem multiple (y : I → M) :
    ∃ (s : D) (x : I → A), post f x = (s.val : R) • y := by
  let := Fintype.ofFinite I
  choose u hu using fun i => IsLocalizedModule.surj D f (y i)
  let c : I → D := fun i => (u i).2
  refine ⟨∏ i, c i,fun i => (∏ j ∈ univ.erase i, c j).val • (u i).1,?_⟩
  funext i
  rw [post_apply,Pi.smul_apply,← prod_erase_mul _ _ (mem_univ i),Submonoid.coe_mul,
    mul_smul,map_smul]
  exact congrArg ((∏ j ∈ univ.erase i, c j).val • ·) (hu i).symm

theorem vanishing (x : I → A) (h : post f x = 0) :
    ∃ s : D, s.val • x = 0 := by
  let := Fintype.ofFinite I
  choose c hc using fun i => (IsLocalizedModule.eq_zero_iff D f (m := x i)).mp (congrFun h i)
  refine ⟨∏ i, c i,?_⟩
  funext i
  rw [Pi.smul_apply,← prod_erase_mul _ _ (mem_univ i),Submonoid.coe_mul,mul_smul,
    show (c i).val • x i = 0 from hc i,smul_zero]
  rfl

end Localize

end
end CommutingLifts.LieVertices.Higher
