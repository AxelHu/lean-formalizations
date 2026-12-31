module
public import CommutingLifts.LieVerticesAbsoluteSplitPerturbation
public import CommutingLifts.LieVerticesAbsoluteSplitExtension

/-!
# Specializing radical calculations to linear endomorphisms
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AbsoluteSplit
noncomputable section

open Finset
open scoped Classical

variable {E W : Type} [Ring E] [IsArtinianRing E] (K : Type) [Field K]
    [AddCommGroup W] [Module K W] (φ : E →+* Module.End K W)

theorem perturbation_of_sum {ι : Type}
    (h : ∀ e : E, ∃ a : K, φ e - a • (1 : Module.End K W) ∈ spread K φ (Ring.jacobson E))
    (s : Finset ι) (c : ι → K) (f : ι → E) (u : Module.End K W)
    (he : u = ∑ i ∈ s, c i • φ (f i)) :
    ∃ a : K, IsNilpotent (u - a • 1) := by
  rw [he]
  exact finite_perturbation K φ h s c f

theorem linear_alternative {u : Module.End K W} {a : K} (ha : IsNilpotent (u - a • 1)) :
    Function.Bijective u ∨ Function.Bijective ((LinearMap.id : Module.End K W) - u) := by
  rcases alternative (B := Module.End K W) K (x := u) (a := a) ha with h|h
  · exact Or.inl ((Module.End.isUnit_iff _).mp h)
  · exact Or.inr ((Module.End.isUnit_iff _).mp h)

end
end CommutingLifts.LieVertices.AbsoluteSplit
