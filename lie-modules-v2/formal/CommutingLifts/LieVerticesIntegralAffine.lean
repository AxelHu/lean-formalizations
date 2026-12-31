module
public import CommutingLifts.LieVerticesIntegralTransport

/-!
# The uniform affine source lattice for every finite elementary abelian group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms MapLift
open Relative.Affine
namespace Source.Elementary

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime] (h : Elementary G p)
    (R : Type) [CommRing R] (K : Type) [Field K]

abbrev lattice :=
  letI := h.abelian
  letI := h.vector
  M p R (Additive G)

abbrev translation : Representation R G (h.lattice R) :=
  letI := h.abelian
  letI := h.vector
  Relative.Affine.rep p R h.action

abbrev reduceMap : h.lattice ℤ →ₗ[ℤ] h.lattice R :=
  letI := h.abelian
  letI := h.vector
  reduce p R (Additive G)

scoped instance lattice_finite : Module.Finite R (h.lattice R) := by
  let := h.abelian
  let := h.vector
  exact Relative.Affine.finite p R (Additive G)

scoped instance lattice_free : Module.Free R (h.lattice R) := by
  let := h.abelian
  let := h.vector
  exact Relative.Affine.free p R (Additive G)

theorem reduction : Change (h.translation ℤ) (h.translation K) (h.reduceMap K) := by
  let := h.abelian
  let := h.vector
  exact Relative.Affine.change p K h.action

theorem localized : IsLocalizedModule (primeIdeal p).primeCompl (h.reduceMap (Zp p)) := by
  let := h.abelian
  let := h.vector
  exact Relative.Affine.localized p

theorem local_move (g : G) (x : h.lattice ℤ) :
    h.reduceMap R (h.translation ℤ g x) = h.translation R g (h.reduceMap R x) := rfl

abbrev flatH :=
  letI := h.abelian
  letI := h.vector
  Relative.Affine.H p K (Additive G)

def comparison :
    h.lattice K ≃ₗ[K] h.flatH K :=
  letI := h.abelian
  letI := h.vector
  Relative.Affine.homology p K h.action

theorem comparison_move (g : G) (x : h.lattice K) :
    h.rep K g (h.comparison K x) = h.comparison K (h.translation K g x) := by
  let := h.abelian
  let := h.vector
  exact Relative.Affine.homology_action p K h.action g x

theorem reverse_move (g : G) (x : h.flatH K) :
    (h.comparison K).symm (h.rep K g x) = h.translation K g ((h.comparison K).symm x) := by
  apply (h.comparison K).injective
  rw [LinearEquiv.apply_symm_apply,← h.comparison_move,LinearEquiv.apply_symm_apply]

end Source.Elementary

end LieVertices

end
end CommutingLifts
