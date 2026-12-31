module

public import CommutingLifts.LieVerticesLocalSplitIndecomposable

/-!
# Finite-dimensional indecomposable representations have the local alternative
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Actual

variable {K G A : Type} [Field K] [Group G] [AddCommGroup A] [Module K A]
    [Module.Finite K A] (ρ : Representation K G A)

theorem finite_end : Module.Finite K (Module.End (MonoidAlgebra K G) ρ.asModule) :=
  Module.Finite.of_injective
    (LinearMap.restrictScalarsₗ K (MonoidAlgebra K G) ρ.asModule ρ.asModule K)
    (LinearMap.restrictScalars_injective K)

/-- This works without finiteness of either the group or the field. -/
theorem field (h : Indecomposable (MonoidAlgebra K G) ρ.asModule) : Local ρ := by
  let := finite_end ρ
  let := StablePowers.finite_dimension K (Module.End (MonoidAlgebra K G) ρ.asModule)
  intro u hu
  let v := endMap ρ u hu
  rcases (primitive_one_iff.mpr h).alternative (x := v) ⟨one_mul _,mul_one _⟩ with
    ⟨n,hn⟩ | ⟨w,hw⟩
  · right
    have hnil : IsNilpotent v := ⟨n+1,hn⟩
    exact (Module.End.isUnit_iff (1-v)).mp hnil.isUnit_one_sub
  left
  have hi : Function.Injective v :=
    Function.LeftInverse.injective (show Function.LeftInverse w v from fun x =>
      LinearMap.congr_fun hw x)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp (show Function.Injective u from hi)⟩

end
end CommutingLifts.LieVertices.LocalSplit
