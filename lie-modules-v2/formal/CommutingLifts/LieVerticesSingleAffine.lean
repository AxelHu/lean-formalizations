module
public import CommutingLifts.LieVerticesSingleTransport

/-!
# Induced affine factors over any finite p-group have local endomorphism rings.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Smith
open Flags.Flat Flags.Flat.Shift Flags.Symmetry
namespace LieLattice

variable {G : Type} [Group G] [Fintype G] {P : Subgroup G} {p : ℕ} [Fact p.Prime]
    (grp : IsPGroup p G) (h : Source.Elementary P p)

section
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def isSingle (σ : Representation R P V) : Prop :=
  Indecomposable (MonoidAlgebra R G) (Norms.act σ).asModule

def isLocal (σ : Representation R P V) : Prop :=
  LocalSplit.Local (Norms.act σ)

def localRing (σ : Representation R P V) : Prop :=
  IsLocalRing (End (MonoidAlgebra R G) (Norms.act σ).asModule)

end
include grp

theorem flag_single (K : Type) [Field K] [CharP K p] :
    isSingle (h.rep K) := by
  let := h.abelian
  let := h.vector
  let := h.action.symmetry (ZMod p)
  let a := h.action.basis (p := p) K
  exact from_whole (h.rep K) (Bundle.realize a) (h.action.induced_single K h.regular grp).1

theorem field_single (K : Type) [Field K] [CharP K p] :
    isSingle (h.translation K) :=
  single_coefficients (ρ := h.rep K) (σ := h.translation K)
    (h.comparison K).symm (h.reverse_move K) (flag_single grp h K)

open scoped Source.Elementary
theorem local_test :
    isLocal (h.translation (Zp p)) := by
  let := h.localized
  exact LocalSplit.induced_local (h.reduction (ZMod p)) (h.reduceMap (Zp p))
    (h.local_move (Zp p)) (field_single grp h (ZMod p))

theorem integral_single :
    isSingle (h.translation (Zp p)) := by
  let := h.localized
  exact LocalSplit.induced_indecomposable (h.reduction (ZMod p)) (h.reduceMap (Zp p))
    (h.local_move (Zp p)) (field_single grp h (ZMod p))

theorem integral_local :
    localRing (h.translation (Zp p)) := by
  let := h.localized
  exact LocalSplit.induced_ring (h.reduction (ZMod p)) (h.reduceMap (Zp p))
    (h.local_move (Zp p)) (field_single grp h (ZMod p))

end LieLattice

end LieVertices

end
end CommutingLifts
