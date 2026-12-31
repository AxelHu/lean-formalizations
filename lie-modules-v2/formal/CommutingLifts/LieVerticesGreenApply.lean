module
public import Mathlib.RingTheory.Finiteness.Prod
public import CommutingLifts.LieVerticesGreenRange

/-!
# Both directions of the correspondence from a single local matching.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green
variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "B" => Ambient K G M P S

variable (M) (A : InducedCorner.Data K P H S D T) [Fintype D] [DecidableEq D]
    (h : H ≤ NormGroup P)

variable [Fintype G]
def components (hs : InducedCorner.ConjugacyStable K S (N := NormGroup P) le_rfl) :
    (near M A h).val.range ≃ₗ[K] (((NormGroup P ⧸ H.subgroupOf (NormGroup P)) ×
      Fin (finrank K T)) → S) :=
  ((eastRange M (A.localProj h)).trans (A.copies h le_rfl hs)).trans
    (LinearEquiv.curry K S _ _).symm

omit [Fintype G] in
theorem component_action (hs : InducedCorner.ConjugacyStable K S (N := NormGroup P) le_rfl)
    (p : P) (x y : (near M A h).val.range)
    (hy : y.val = MonoidAlgebra.of K G p.val • x.val)
    (r : (NormGroup P ⧸ H.subgroupOf (NormGroup P)) × Fin (finrank K T)) :
    components M A h hs y r = MonoidAlgebra.of K P p • components M A h hs x r := by
  have q : eastRange M (A.localProj h) y =
      A.localShift h (Subgroup.inclusion (A.le.trans h) p) (eastRange M (A.localProj h) x) :=
    Subtype.ext ((congrArg (rightRead M) hy).trans (right_move M p.val _))
  change A.copies h le_rfl hs (eastRange M (A.localProj h) y) r.1 r.2 =
    MonoidAlgebra.of K P p • A.copies h le_rfl hs (eastRange M (A.localProj h) x) r.1 r.2
  rw [q,A.copies_shift]
  rfl

instance ambientFinite [FiniteDimensional K M] [FiniteDimensional K S] : FiniteDimensional K B :=
  by
    let : Module.Finite K (indSpace K P S) :=
      Module.Finite.of_injective (indSpace K P S).subtype (Submodule.injective_subtype _)
    let : Module.Finite K (inducedRep K P S).asModule :=
      Module.Finite.equiv (inducedRep K P S).asModuleEquiv.symm
    have h := Module.Finite.prod (R := K) (M := M) (N := (inducedRep K P S).asModule)
    exact Module.Finite.equiv tandem.symm

variable [FiniteDimensional K M] [FiniteDimensional K S]
    (hs : InducedCorner.ConjugacyStable K S (N := NormGroup P) le_rfl)
    (hi : Indecomposable (MonoidAlgebra K P) S) (hv : Vertex K (⊤ : Subgroup P) S)
include hs hi hv in
theorem detects_near : Detect (normal P) (near M A h) :=
  detect_copies K P (near M A h) (near_idem M A h) (components M A h hs)
    (component_action M A h hs) hi hv

include hs hi hv in
theorem induced_pair (e : invariantRing G (End K B))
    (he : Primitive e) (ht : AtVertex P e)
    (match_local : Same (localize P e) (localize P (full M A))) :
    Pair P e (near M A h) (full M A) := by
  let : StablePowers (End K B) := StablePowers.finite_dimension K _
  have h₁ := local_support M A h
  rw [h₁] at match_local
  exact pair P he ht (near_idem M A h)
    (detects_near M A h hs hi hv) match_local h₁

end Green

end LieVertices

end
end CommutingLifts
