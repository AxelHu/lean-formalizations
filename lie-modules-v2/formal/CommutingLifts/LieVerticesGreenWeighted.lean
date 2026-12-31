module
public import CommutingLifts.LieVerticesGreenBoardCut

/-!
# Weighted sums of chain cycles and their pointwise values in homology.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {X Y Z K : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {d : Matrix X X K} {e : Matrix Y Y K} {D : Matrix Z Z K}

variable {J M : Type} [Fintype J] [AddCommGroup M] [Module K M]

def weighted (weight : J → K) (t : J → cycles d) : cycles d :=
  ∑ j, constantMap d (weight j) * t j

theorem weighted_entries (weight : J → K) (t : J → cycles d) (x y : X) :
    (weighted weight t).val x y = ∑ j, weight j * (t j).val x y := by
  change (cycles d).subtype (∑ j, constantMap d (weight j) * t j) x y = _
  rw [map_sum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change ((weight j • (1 : Matrix X X K)) * (t j).val) x y = _
  rw [smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]

theorem read_factor (sq : d*d = 0) (f : Homology (lin d) ≃ₗ[K] M) (c : K) :
    read sq f (constantMap d c) = c • 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨u,rfl⟩ := f.surjective y
  obtain ⟨x,rfl⟩ := (boundaries (lin d)).mkQ_surjective u
  rw [read_mk,LinearMap.smul_apply,one_apply_eq_self,← map_smul,← map_smul]
  congr 2
  apply Subtype.ext
  change lin (c • (1 : Matrix X X K)) x.val = c • x.val
  unfold lin
  rw [map_smul,map_one,LinearMap.smul_apply,one_apply_eq_self]

theorem read_weighted (sq : d*d = 0) (f : Homology (lin d) ≃ₗ[K] M)
    (weight : J → K) (t : J → cycles d) (v : M) :
    read sq f (weighted weight t) v = ∑ j, weight j • read sq f (t j) v := by
  rw [weighted,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,read_factor,smul_mul_assoc,one_mul,
    LinearMap.smul_apply]

end Green

end LieVertices

end
end CommutingLifts
