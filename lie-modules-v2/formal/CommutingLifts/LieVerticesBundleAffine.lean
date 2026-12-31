module
public import CommutingLifts.LieVerticesBundleVertex

/-!
# All fixed-coset dimensions and the vertex of induced affine homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Bundle
namespace Flags.Flat.Shift
open Symmetry

variable {G U : Type} [Group G] [Fintype G] {P V : Subgroup G}
    [AddCommGroup U] [Finite U] (s : Shift P U)
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U] (K : Type) [Field K] [CharP K p]
    (reg : Function.Bijective s.move) (grp : IsPGroup p G)

abbrev basis :=
  letI := s.symmetry (ZMod p)
  down P (AffineSubspace (ZMod p) U) K

abbrev upToGroup :=
  letI := s.symmetry (ZMod p)
  induced (s.basis (p := p) K)

include reg grp in
theorem all_degrees (V : Subgroup G) :
    letI := s.symmetry (ZMod p)
    (s.upToGroup (p := p) K).At V ((height p P : ℤ) - height p V + 1) := by
  let := s.symmetry (ZMod p)
  refine at_induced (s.basis (p := p) K) _ ?_
  intro i
  have e : height p (seen i) = height p V := congrArg (Nat.log p) (seen_card i)
  rw [← e]
  exact chains_at K (seen_p (grp.to_subgroup V) i) s reg

include reg grp in
theorem induced_dimension (V : Subgroup G) :
    letI := s.symmetry (ZMod p)
    finrank K (localH (s.basis (p := p) K) V) =
      Nat.card (fixedPoints V (G ⧸ P)) * size p (height p P - height p V) := by
  let := s.symmetry (ZMod p)
  refine local_dimension (s.basis (p := p) K) (grp.to_subgroup V) _ ?_
  intro i
  let gv := seen_p (grp.to_subgroup V) i
  have h := s.residual_size (seen i) reg K gv
  have e : height p (seen i) = height p V := congrArg (Nat.log p) (seen_card i)
  rw [(s.localHomology K gv).asModuleEquiv.finrank_eq,e] at h
  exact h

include reg grp in
theorem induced_single :
    letI := s.symmetry (ZMod p)
    Indecomposable (MonoidAlgebra K G) (s.upToGroup (p := p) K).space ∧
    Vertex K P (s.upToGroup (p := p) K).space := by
  let := s.symmetry (ZMod p)
  apply Bundle.single (s.basis (p := p) K) grp (fun V => ⟨_,s.all_degrees K reg grp V⟩)
  · intro Q _ hq
    exact s.local_vanish K ((grp.to_subgroup P).to_subgroup Q) reg hq
  · rw [s.induced_dimension K reg grp P,Nat.sub_self]
    simpa [size] using Nat.card_congr (fixedEquiv P)

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
