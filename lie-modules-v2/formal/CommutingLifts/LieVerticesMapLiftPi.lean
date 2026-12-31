module

public import CommutingLifts.LieVerticesMapLiftTransport

/-!
# Simultaneous coefficient change on finite dependent products
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open Submodule

variable {K ι : Type} [Field K] {A V : ι → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (f : ∀ i, A i →ₗ[ℤ] V i)

theorem single (i : ι) (x : A i) :
    (LinearMap.single K V i) (f i x) =
      LinearMap.piMap f (LinearMap.single ℤ A i x) := by
  funext j
  change Pi.single i (f i x) j = f j (Pi.single i x j)
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

variable {f} [Fintype ι] [∀ i, Free ℤ (A i)] [∀ i, Module.Finite ℤ (A i)]

theorem pi (h : ∀ i, Extension K (f i)) : Extension K (LinearMap.piMap f) where
  spans := by
    intro y hy
    clear hy
    let S := span K (Set.range (LinearMap.piMap f))
    have hs (i : ι) (v : V i) : (LinearMap.single K V i) v ∈ S := by
      have hv := (h i).spans (show v ∈ (⊤ : Submodule K (V i)) from mem_top)
      induction hv using span_induction with
      | mem z hz =>
        obtain ⟨x,rfl⟩ := hz
        exact subset_span ⟨_,(single f i x).symm⟩
      | zero => rw [map_zero]; exact S.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
      | smul r x _ hx => rw [map_smul]; exact S.smul_mem r hx
    have he : (∑ i, LinearMap.single K V i (y i)) = y := by
      funext i
      change (LinearMap.proj (R := K) (φ := V) i) (∑ j, LinearMap.single K V j (y j)) = _
      rw [map_sum,sum_eq_single_of_mem i (mem_univ i)]
      · exact Pi.single_eq_same i (y i)
      intro j _ hj
      exact Pi.single_eq_of_ne (Ne.symm hj) (y j)
    rw [← he]
    exact S.sum_mem fun i _ => hs i _
  size := by
    let : ∀ i, Module.Finite K (V i) := fun i => finite (h i)
    rw [finrank_pi_fintype,finrank_pi_fintype]
    exact sum_congr rfl fun i _ => (h i).size

end
end CommutingLifts.LieVertices.MapLift
