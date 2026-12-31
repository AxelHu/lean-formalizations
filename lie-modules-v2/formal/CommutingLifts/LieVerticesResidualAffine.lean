module
public import CommutingLifts.LieVerticesResidualLine
public import CommutingLifts.LieVerticesResidualAbsolute
public import CommutingLifts.LieVerticesSourceSize

/-!
# Absolute indecomposability of the actual affine source under arbitrary scalar extension.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Flags Flags.Flat Flags.Flat.Shift
open Flags.Symmetry
namespace Source.Elementary

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (h : Elementary G p) (K : Type) [Field K] [CharP K p]

theorem scalar : Residual.Scalar K G (h.affine K) := by
  let := h.abelian
  let := h.vector
  let := h.action.symmetry (ZMod p)
  let D := AffineSubspace (ZMod p) (Additive G)
  have all (Q : Subgroup G) (_ : Q ≤ ⊤) : Symmetry.Admits (Symmetry.stable Q D) := by
    obtain ⟨a,ha⟩ := h.action.fixed_degree (ZMod p) Q
    exact ⟨a,_,ha⟩
  let gp := h.pgroup.to_subgroup ⊤
  obtain ⟨c,hc⟩ := Symmetry.chain_tracked K gp all
  let F := h.action.localHomology K gp
  let _ : FiniteDimensional K F.asModule :=
    Module.Finite.of_injective F.asModuleEquiv.toLinearMap F.asModuleEquiv.injective
  exact Residual.from_line c (hc.scalar _ _ _ _ _)
    ((h.action.same_local K gp).trans (h.action.at_all K h.pgroup h.regular))

theorem absolute (L : Type) [Field L] [Algebra K L] :
    Indecomposable (MonoidAlgebra L G) (CycleCount.baseRep L (h.rep K)).asModule := by
  let := h.abelian
  let := h.vector
  let := h.action.symmetry (ZMod p)
  exact AbsoluteSplit.indecomposable L (h.rep K) (h.indecomposable K).1 (h.scalar K)

end Source.Elementary

end LieVertices

end
end CommutingLifts
