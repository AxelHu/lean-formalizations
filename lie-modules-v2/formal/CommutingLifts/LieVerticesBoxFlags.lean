module
public import CommutingLifts.LieVerticesBoxSummands
public import CommutingLifts.LieVerticesSourceSize
public import CommutingLifts.LieVerticesBooleanFlags

/-!
# Chain and cochain systems of a finite lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction
namespace Flags.Symmetry

def up (G D K : Type) [Group G] [Lattice D] [BoundedOrder D] [Fintype D]
    [Symmetry G D] [Field K] : Box.System G K (Full D) where
  w i := -rank i
  d := mat D K
  hw g i := congrArg Neg.neg (grades g i)
  hd := matrix K
  step := homogeneous K
  square := square K _ _

def down (G D K : Type) [Group G] [Lattice D] [BoundedOrder D] [Fintype D]
    [Symmetry G D] [Field K] : Box.System G K (Full D) where
  w i := - -rank i
  d := (mat D K)ᵀ
  hw g i := congrArg (fun t => - -t) (grades g i)
  hd := boundaries_fixed K
  step := chain_step K
  square := Morse.Matching.transpose_sq (square K _ _)

variable {G D : Type} [Group G] [Lattice D] [BoundedOrder D] [Fintype D]
    [Symmetry G D] (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Subgroup G} (gp : IsPGroup p P)

include gp in
theorem co_degree {n : ℤ} (a : Rule (⊥ : stable P D) ⊤) (ha : a.Single n) :
    (up G D K).At P (-n) := by
  apply (restricted_matching K a ha).concentrated
  · exact fun i j => homogeneous K i.val j.val
  · exact restricted_square gp (matrix (G := G) K) (square K _ _)

include gp in
theorem chain_degree {n : ℤ} (a : Rule (⊥ : stable P D) ⊤) (ha : a.Single n) :
    (down G D K).At P n := by
  have h := fixed_homology K gp a ha
  rw [neg_neg] at h
  exact h

end Flags.Symmetry

end LieVertices

end
end CommutingLifts
