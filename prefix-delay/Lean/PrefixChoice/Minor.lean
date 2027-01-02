module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Matching the support of a rectangular factor

All rows are expanded at once. A nonzero determinant term must
use a different intermediate index for each row. No square shape
or regularity of the fibres of the first matrix is needed.
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset Matrix

variable {Y X R : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [CommRing R]

theorem support_injection (a : Y → X → R) (b : X → Y → R)
    (h : (Matrix.of fun y z => ∑ x, a y x * b x z).det ≠ 0) :
    ∃ g : Y ↪ X, ∀ y, a y (g y) ≠ 0 := by
  let L : (Y → R) [⋀^Y]→ₗ[R] R := detRowAlternating
  have e : (fun y => ∑ x, a y x • b x) =
      (fun y z => ∑ x, a y x * b x z) := by
    ext y z
    simp
  have hn : L.toMultilinearMap (fun y => ∑ x, a y x • b x) ≠ 0 := by
    rw [e]
    exact h
  rw [MultilinearMap.map_sum L.toMultilinearMap
      (fun y x => a y x • b x)] at hn
  obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [MultilinearMap.map_smul_univ L.toMultilinearMap
    (fun y => a y (g y)) (fun y => b (g y))] at hg
  have inj : Function.Injective (b ∘ g) := by
    by_contra he
    have hz : L.toMultilinearMap (fun y => b (g y)) = 0 :=
      L.map_eq_zero_of_not_injective _ he
    exact hg (by rw [hz,smul_zero])
  refine ⟨⟨g,inj.of_comp⟩,fun y hy => ?_⟩
  change a y (g y) = 0 at hy
  apply hg
  rw [prod_eq_zero (mem_univ y) (by simpa using hy), zero_smul]

end PrefixChoice.Delay
