module
public import CommutingLifts.LieVerticesMarksTransport
public import CommutingLifts.LieVerticesMarksLaw

/-!
# Copies in the actual restriction of an affine source, including rank zero
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
open Flags Flags.Symmetry Flags.Flat Flags.Flat.Shift
namespace Source.Elementary

variable {G : Type} [Group G] [Fintype G] (T : Subgroup G)
    {p : ℕ} [Fact p.Prime] (e : Elementary G p) (K : Type) [Field K] [CharP K p]

abbrev system :=
  letI := e.abelian
  letI := e.vector
  letI := e.action.symmetry (ZMod p)
  down G (AffineSubspace (ZMod p) (Additive G)) K

abbrev slice :=
  letI := e.abelian
  letI := e.vector
  letI := e.action.symmetry (ZMod p)
  (e.system K).cut T

abbrev sectionSpace :=
  letI := e.abelian
  letI := e.vector
  letI := e.action.symmetry (ZMod p)
  (e.slice T K).space

omit [CharP K p] in
theorem restriction :
    Nonempty (Restriction K T (e.affine K) (e.sectionSpace T K)) := by
  let := e.abelian
  let := e.vector
  let := e.action.symmetry (ZMod p)
  exact (e.system K).cut_rep T

theorem profile {ι : Type} [Fintype ι] (d : Parts K T (e.sectionSpace T K) ι) :
    ∃ Q : ι → Subgroup T, (∀ i, Vertex K (Q i) (d.summand i)) ∧
      (∀ i, ∃ h : Elementary (Q i) p, Marks.Whole K (Q i) (d.summand i) (h.affine K)) ∧
      Counting.Copies p T Q (fun j => size p (height p G - j)) := by
  let := e.abelian
  let := e.vector
  let := e.action.symmetry (ZMod p)
  have sl : (e.system K).Slope p (height p G) :=
    fun V => chains_at K (e.pgroup.to_subgroup V) e.action e.regular
  let ht := Counting.elementary
    (Counting.supported_down (Counting.supported_regular e) (le_top : T ≤ ⊤))
  refine (e.system K).cut_copies sl e.pgroup ht _ ?_ d
  intro P
  let gp := e.pgroup.to_subgroup P
  exact (e.action.localHomology K gp).asModuleEquiv.finrank_eq.symm.trans
    (e.action.residual_size P e.regular K gp)

end Source.Elementary

end LieVertices

end
end CommutingLifts
