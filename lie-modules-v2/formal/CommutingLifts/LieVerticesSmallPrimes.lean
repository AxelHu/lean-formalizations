module
public import CommutingLifts.LieVerticesTritMatrices

/-!
# Small modular tables and scalar extension of the checked entries
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

def modular (p d : ℕ) : Ops (Mat (ZMod p) d) where
  zero := 0
  one _ := 1
  plus a b := a + b
  neg a := -a
  mask _ m := Matrix.diagonal fun i => if i.val < m then 1 else 0
  term _ k a b := if hk : k < d then
    Matrix.of fun i j => a i ⟨k, hk⟩ * b ⟨k, hk⟩ j else 0

def tables (K : Type) [Field K] (p d : ℕ) [CharP K p] : Realizes K (modular p d) d where
  read a := a.map (ZMod.castHom (dvd_refl p) K)
  zero := by ext; simp [modular]
  one := Matrix.map_one _ (map_zero _) (map_one _)
  plus a b := Matrix.map_add _ (map_add _) a b
  neg a := Matrix.map_neg _ (map_neg _) a
  mask m := by
    ext i j
    by_cases he : i = j <;> by_cases hi : i.val < m <;>
      simp [modular, block, he, hi] at *
  term i j k a b := by
    simp [modular, k.isLt]

end Packed

end LieVertices

end
end CommutingLifts
