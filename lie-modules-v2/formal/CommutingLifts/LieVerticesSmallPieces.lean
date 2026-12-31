module

public import CommutingLifts.LieVerticesSmallOccurrences

/-!
# Projective and projective-free parts as actual ranges

Select all primitive constituents having the chosen property.
The resulting projective and projective-free pieces are submodules
of the given module, with ordinary retractions. No choice of
representatives of isomorphism classes is involved.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module

namespace Selected

variable {K G M ι : Type} [Field K] [Group G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] (d : Parts K G M ι)

local notation "A" => MonoidAlgebra K G


def cut (S : Finset ι) : End A M :=
  (invariantEquiv K G M).symm (∑ i ∈ S, d.p i)

theorem cut_idem (S : Finset ι) : IsIdempotentElem (cut d S) :=
  (Family.sum_idempotent d S).map (invariantEquiv K G M).symm

def piece (S : Finset ι) : Submodule A M := (cut d S).range

def ret (S : Finset ι) : Retract A M (piece d S) := Retract.ofIdem (cut_idem d S)

theorem ret_projector (S : Finset ι) : (ret d S).projector = ∑ i ∈ S, d.p i :=
  (invariantEquiv K G M).apply_symm_apply _

theorem piece_indecomposable (S : Finset ι) :
    Indecomposable A (piece d S) ↔ S.card = 1 := by
  rw [← (ret d S).projector_primitive,ret_projector,Family.sum_primitive]

def good : Finset ι := univ.filter fun i => Projective A (d.summand i)

def bad : Finset ι := univ.filter fun i => ¬ Projective A (d.summand i)

def projectivePart : Submodule A M := piece d (good d)

def projectiveFreePart : Submodule A M := piece d (bad d)

abbrev Nonprojects := {i : ι // ¬Projective A (d.summand i)}

theorem projectiveFreePart_iff :
    Indecomposable A (projectiveFreePart d) ↔ Fintype.card (Nonprojects d) = 1 := by
  unfold projectiveFreePart Nonprojects
  rw [piece_indecomposable,Fintype.card_subtype]
  rfl

variable [Fintype G]

theorem projective : Projective A (projectivePart d) := by
  apply (ret d (good d)).projector_projective.mp
  rw [ret_projector]
  exact trace_sum _ _ fun i hi => (occurrence_trace d i).mpr (mem_filter.mp hi).2

theorem projective_free [FiniteDimensional K M]
    {U : Type} [AddCommGroup U] [Module K U] [Module A U] [IsScalarTower K A U]
    (s : Retract A (projectiveFreePart d) U) (hp : Projective A U) : ¬Nontrivial U := by
  intro hn
  let t := ret d (bad d)
  have hs : Inside (∑ i ∈ bad d, d.p i) (t.comp s).projector := by
    rw [← ret_projector]
    exact (t.inside_comp s).map (invariantEquiv K G M).toRingHom
  obtain ⟨i,hi,h⟩ := occurrence_of_projector d (t.comp s).projector_idem
    ((t.comp s).projector_nonzero.mpr hn) ((t.comp s).projector_projective.mpr hp) hs
  exact (mem_filter.mp hi).2 h

end Selected

end
end CommutingLifts.LieVertices.Small
