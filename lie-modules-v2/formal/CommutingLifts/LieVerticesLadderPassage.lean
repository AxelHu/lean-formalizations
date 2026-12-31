module
public import CommutingLifts.LieVerticesLadderDescent
public import CommutingLifts.LieVerticesHigherSylow
public import CommutingLifts.LieVerticesMarksNested

/-!
# Square-free exponent for a subgroup from local coefficient splittings on its Sylow groups.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Fintype G]

theorem sub_killed {T : Subgroup (Sn n)} (ht : IsPGroup p T)
    (d : ByRestriction (B p) (Norms.sub (lieRep (Zp p) n) T)) (i : ℕ)
    (x : GroupH (Norms.sub (lieRep ℤ n) T) (i+1)) : p • x = 0 := by
  let := zp_charZero p
  let := zp_pid p
  let := local_lie p n
  exact descend _ (Norms.sub (lieRep (Zp p) n) T) (localLie p n)
    (fun g => localLie_move p n g.val) ht i (d.killed i) x

theorem squarefree_of_lattices
    (d : ∀ (q : ℕ) [Fact q.Prime] (T : Subgroup (Sn n)), IsPGroup q T →
      ByRestriction (B q) (Norms.sub (lieRep (Zp q) n) T))
    (H : Subgroup (Sn n)) (i : ℕ) :
    Squarefree (AddMonoid.exponent (GroupH (Norms.sub (lieRep ℤ n) H) (i+1))) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq h
  let : Fact q.Prime := ⟨hq⟩
  let T : Sylow q H := Classical.arbitrary _
  have k : ∀ x : GroupH (Norms.sub (Norms.sub (lieRep ℤ n) H) T.toSubgroup) (i+1),
      q • x = 0 := by
    intro x
    let e := Model.changeGroup (Marks.flat T.toSubgroup)
      (Norms.sub (lieRep ℤ n) (T.toSubgroup.map H.subtype)) (i+1)
    have ht := T.isPGroup.map H.subtype
    exact e.injective ((map_nsmul e q x).trans
      ((sub_killed ht (d q _ ht) i (e x)).trans (map_zero e).symm))
  exact T.not_dvd_index (Nat.dvd_of_mul_dvd_mul_left hq.pos
    (h.trans (index_bound _ _ (i+1) q k)))

end LieLattice

end LieVertices

end
end CommutingLifts
