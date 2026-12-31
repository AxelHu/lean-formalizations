module

public import CommutingLifts.LieVerticesRetracts
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An annihilator test for a cyclic module

If all endomorphisms send a cyclic vector into a fixed line, the
endomorphism algebra consists of scalars. A useful special case
in dimension two tests a single annihilating relation that fails
on a translate of the vector.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Module Actual

variable {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [FiniteDimensional K M] [Nontrivial M]

theorem cyclic_scalar {v : M} (hv : ∀ y : M, ∃ a : A, a • v = y)
    (E : Submodule K M) (hd : finrank K E ≤ 1)
    (he : ∀ f : Module.End A M, f v ∈ E)
    (f : Module.End A M) : ∃ c : K, ∀ x, f x = c • x := by
  have hv₀ : v ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := exists_ne (0 : M)
    obtain ⟨a,rfl⟩ := hv y
    exact hy (by rw [h,smul_zero])
  let u : E := ⟨v,he 1⟩
  have hu : u ≠ 0 := fun h => hv₀ (congrArg Subtype.val h)
  have : Nontrivial E := ⟨u,0,hu⟩
  have hd' : finrank K E = 1 := le_antisymm hd Module.finrank_pos
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp hd' ⟨f v,he f⟩
  have hcv : c • v = f v := congrArg Subtype.val hc
  refine ⟨c,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := hv x
  rw [map_smul,← hcv,smul_comm]

theorem cyclic_indecomposable {v : M} (hv : ∀ y : M, ∃ a : A, a • v = y)
    (E : Submodule K M) (hd : finrank K E ≤ 1)
    (he : ∀ f : Module.End A M, f v ∈ E) : Indecomposable A M := by
  refine ⟨inferInstance,fun h => ?_⟩
  obtain ⟨f,hi,h₀,h₁⟩ := split_iff.mp h
  obtain ⟨c,hc⟩ := cyclic_scalar hv E hd he f
  by_cases hz : c = 0
  · apply h₀
    ext x
    rw [hc,hz,zero_smul,LinearMap.zero_apply]
  · apply h₁
    apply LinearMap.ext
    intro x
    have hh : f (f x) = f x := DFunLike.congr_fun hi.eq x
    rw [hc (f x)] at hh
    exact smul_right_injective M hz (hh.trans (hc x))

theorem cyclic_two (K : Type) [Field K] [Algebra K A] [Module K M]
    [IsScalarTower K A M] [FiniteDimensional K M] (hd : finrank K M = 2)
    {v : M} (hv : ∀ y : M, ∃ a : A, a • v = y)
    (t : A) (ht : t • v = 0) (u : M) (hu : t • u ≠ 0) : Indecomposable A M := by
  let T : Module.End K M :=
    { toFun := fun x => t • x
      map_add' := smul_add t
      map_smul' := fun c x => smul_comm t c x }
  have hp : T.ker ≠ ⊤ := fun h =>
    hu (LinearMap.mem_ker.mp (show u ∈ T.ker by rw [h]; exact Submodule.mem_top))
  have hs := Submodule.finrank_lt hp
  refine cyclic_indecomposable hv T.ker (by omega) ?_
  intro f
  change t • f v = 0
  rw [← map_smul,ht,map_zero]

end
end CommutingLifts.LieVertices.Small
