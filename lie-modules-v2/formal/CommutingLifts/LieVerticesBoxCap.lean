module
public import CommutingLifts.LieVerticesBoxMatch

/-!
# Identify every full-vertex cap of the partition module for a free elementary action
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
open Flags Flags.Symmetry
open scoped Flags.Flat Flags.Boolean Flags.Partition

namespace Source

variable {G V U X : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]
  (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
  [IsScalarTower K (MonoidAlgebra K G) U]

abbrev part (G X K : Type) [Group G] [MulAction G X] [Fintype X] [Field K] :=
  (up G (Setoid X) K).space

def usingIso {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : N ≃ₗ[R] M) : Retract R M N :=
  ⟨e.toLinearMap,e.symm.toLinearMap,e.symm_apply_apply⟩

theorem cap (gp : IsPGroup p G) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (s : Flat.Shift G V) (reg : Function.Bijective s.move)
    (x : X) (free : ∀ (g : G) (y : X), g • y = y → g = 1)
    (r : Retract (MonoidAlgebra K G) (part G X K) U)
    (hu : Indecomposable (MonoidAlgebra K G) U)
    (hv : Vertex K (⊤ : Subgroup G) U) :
    Nonempty (U ≃ₗ[MonoidAlgebra K G] (s.homology (p := p) K).asModule) := by
  let := s.symmetry (ZMod p)
  obtain ⟨e⟩ := s.without_line K reg gp X
  obtain ⟨ha,hb⟩ := s.affine_cap K reg gp
  exact Box.System.common (up G (Setoid X) K) (s.adjusted (p := p) K X) gp
    (s.matching_degrees K reg gp x free) r (usingIso e) hu ha hv hb

theorem Elementary.identify (h : Elementary G p)
    (x : X) (free : ∀ (g : G) (y : X), g • y = y → g = 1)
    (r : Retract (MonoidAlgebra K G) (part G X K) U)
    (hu : Indecomposable (MonoidAlgebra K G) U)
    (hv : Vertex K (⊤ : Subgroup G) U) :
    Nonempty (U ≃ₗ[MonoidAlgebra K G] (h.affine K)) := by
  let := h.abelian
  let := h.vector
  exact cap K h.pgroup h.action h.regular x free r hu hv

end Source

end LieVertices

end
end CommutingLifts
