module
public import CommutingLifts.LieVerticesMarksCut

/-!
# Systems whose local degrees decrease by one per rank have affine caps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
namespace Box.System

variable {G X K : Type} [Group G] [Field K] [Fintype X] [MulAction G X]
    (a : System G K X) {T : Subgroup G} [DecidableEq X]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] {k : ℤ}

open Flags Flags.Symmetry Flags.Flat Flags.Flat.Shift
/-- Every local degree varies with slope -1 in subgroup rank. -/
def Slope (p : ℕ) (k : ℤ) := ∀ V, a.At V (k - height p V + 1)

omit [Fintype G] [Fact p.Prime] [CharP K p] in
theorem Slope.cut (h : a.Slope p k) (T : Subgroup G) : (a.cut T).Slope p k := by
  intro V
  have e := congrArg (Nat.log p) (Nat.card_congr (Marks.flat V).toEquiv)
  rw [show height p V = height p (V.map T.subtype) from e]
  exact a.at_cut V (h _)

variable {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

theorem affine_top (e : Source.Elementary G p) (h : a.Slope p k)
    (r : Retract (MonoidAlgebra K G) a.space U)
    (hi : Indecomposable (MonoidAlgebra K G) U)
    (hv : Vertex K (⊤ : Subgroup G) U) :
    Nonempty (U ≃ₗ[MonoidAlgebra K G] (e.affine K)) := by
  let := e.abelian
  let := e.vector
  let := e.action.symmetry (ZMod p)
  let b := Flags.Symmetry.down G (AffineSubspace (ZMod p) (Additive G)) K
  let z := k - height p G
  obtain ⟨hs,ht⟩ := e.indecomposable K
  let t : Retract (MonoidAlgebra K G) (b.adjust z).space (e.affine K) :=
    ⟨LinearMap.id,LinearMap.id,fun _ => rfl⟩
  refine a.common (b.adjust z) e.pgroup ?_ r t hi hs hv ht
  intro V
  refine ⟨_,h V,?_⟩
  have hV := chains_at K (e.pgroup.to_subgroup V) e.action e.regular
  have hz := b.at_adjust V hV z
  rw [show (height p G : ℤ) - height p V + 1 + z = k - height p V + 1 by unfold z; omega] at hz
  exact hz

end Box.System

end LieVertices

end
end CommutingLifts
