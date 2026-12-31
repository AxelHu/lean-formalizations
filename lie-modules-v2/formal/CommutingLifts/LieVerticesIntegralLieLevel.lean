module
public import CommutingLifts.LieVerticesAffineAdjusted

/-!
# Cyclic marks and the partition model of the modular Lie ideal.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Flat.Shift
open scoped Flags.Partition
open Counting Norms Smith OrbitRank
namespace LieLattice

variable {n p : ℕ} [hp : Fact p.Prime] {T : Subgroup (Sn n)} {P : Subgroup T}
    (s : Supported P (Letter n) p) (hn : 1 ≤ n)

abbrev into (P : Subgroup T) : P →* Sn n := T.subtype.comp P.subtype

include s hn

theorem level_lie (K : Type) [Field K] [CharP K p] (Q : Subgroup P) :
    level (up P (Setoid (Letter n)) K) Q = localSize p n (height p Q) := by
  have h : Supported (Q.map P.subtype) (Letter n) p :=
    supported_down s (by
      rintro _ ⟨x,_,rfl⟩
      exact x.property)
  obtain ⟨hd,hr⟩ := Marks.row K hn h
  have ht : height p Q = height p (Q.map P.subtype) :=
    congrArg (Nat.log p) (Nat.card_congr (Marks.flat Q).toEquiv)
  change finrank K (Marks.fixedH K Q (Letter n)) = _
  rw [(Marks.flat_homology Q K (X := Letter n)).finrank_eq, hr, ht, localSize,
    orbitFactor, ite_eq_left hd]

theorem modular_lie (K : Type) [Field K] [CharP K p] :
    Affords (up P (Setoid (Letter n)) K) ((lieRep K n).comp (into P)) := by
  let := Counting.letter_nonempty hn
  let u := Path.dynkin K hn
  refine ⟨(TraceRank.lieIso K n).trans u.symm,?_⟩
  intro g v
  have gp : IsPGroup p (P.map T.subtype) := (elementary s).pgroup.of_equiv (Marks.flat P)
  have ht : Path.twist K (into P g) = 1 := Source.no_sign K gp (Marks.flat P g)
  apply u.injective
  change u ((up P (Setoid (Letter n)) K).rep g (u.symm (TraceRank.lieIso K n v))) =
    u (u.symm (TraceRank.lieIso K n (lieRep K n (into P g) v)))
  rw [u.apply_symm_apply,TraceRank.lieIso_move]
  have he := Path.twist_action K hn (into P g) (u.symm (TraceRank.lieIso K n v))
  change _ = Path.twist K (into P g) •
    (MonoidAlgebra.of K (Sn n) (into P g) • u (u.symm (TraceRank.lieIso K n v))) at he
  rw [ht,one_smul,u.apply_symm_apply] at he
  exact he

end LieLattice

end LieVertices

end
end CommutingLifts
