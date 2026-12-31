module
public import CommutingLifts.LieVerticesAbsoluteSplitRadical

/-!
# Finite scalar combinations of endomorphisms split modulo the radical
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AbsoluteSplit
noncomputable section

open Finset
open scoped Classical

variable {E B : Type} [Ring E] [Ring B] (K : Type) [Field K] [Algebra K B]
    (φ : E →+* B)

variable [IsArtinianRing E]

theorem finite_perturbation {ι : Type}
    (h : ∀ e : E, ∃ a : K, φ e - a • (1 : B) ∈ spread K φ (Ring.jacobson E))
    (s : Finset ι) (c : ι → K) (f : ι → E) :
    ∃ a : K, IsNilpotent ((∑ i ∈ s, c i • φ (f i)) - a • (1 : B)) := by
  choose a ha using h
  refine ⟨∑ i ∈ s, c i * a (f i),spread_nil K φ ?_⟩
  rw [sum_smul,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [mul_smul,← smul_sub]
  exact Submodule.smul_mem _ _ (ha (f i))

theorem alternative {x : B} {a : K} (h : IsNilpotent (x - a • (1 : B))) :
    IsUnit x ∨ IsUnit (1 - x) := by
  by_cases ha : a = 0
  · rw [ha,zero_smul,sub_zero] at h
    exact Or.inr h.isUnit_one_sub
  left
  rw [← Algebra.algebraMap_eq_smul_one] at h
  have hu : IsUnit (algebraMap K B a) := (isUnit_iff_ne_zero.mpr ha).map _
  have hm := h.isUnit_add_right_of_commute hu (Algebra.commutes _ _).symm
  rwa [sub_add_cancel] at hm

end
end CommutingLifts.LieVertices.AbsoluteSplit
