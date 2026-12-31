module
public import CommutingLifts.LieVerticesLadderListed

/-!
# Square-free exponent in every positive degree for the actual integral Lie module on any subgroup.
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

open Flags.Partition Counting

variable {T : Subgroup (Sn n)} {I : Type} [Finite I] {Q : I → Subgroup T}
    (h : ∀ i, Supported (Q i) (Letter n) p)

theorem by_form {R : Type} [CommRing R] (D : Form h R) :
    ByRestriction (B p) (Norms.sub (lieRep R n) T) :=
  Higher.Components.listed (σ := fun i => (elementary (h i)).translation R)
    (a := fun i => Flags.Flat.Shift.height p (Q i)) D
    (fun i => (elementary (h i)).listed R)

theorem local_sources (hn : 1 ≤ n) (ht : IsPGroup p T) :
    ByRestriction (B p) (Norms.sub (lieRep (Zp p) n) T) := by
  obtain ⟨I,fi,Q,h,⟨D⟩,_⟩ := restriction hn ht
  exact by_form h D

theorem elementary_torsion (hn : 1 ≤ n) (ht : IsPGroup p T) (i : ℕ)
    (x : GroupH (Norms.sub (lieRep ℤ n) T) (i+1)) : p • x = 0 :=
  sub_killed ht (local_sources hn ht) i x

theorem squarefree (hn : 1 ≤ n) (H : Subgroup (Sn n)) (i : ℕ) :
    Squarefree (AddMonoid.exponent (GroupH (Norms.sub (lieRep ℤ n) H) (i+1))) :=
  squarefree_of_lattices (fun _ _ _ ht => local_sources hn ht) H i

theorem symmetric_squarefree (hn : 1 ≤ n) (i : ℕ) :
    Squarefree (AddMonoid.exponent (GroupH (lieRep ℤ n) (i+1))) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq h
  let : Fact q.Prime := ⟨hq⟩
  let T : Sylow q (Sn n) := Classical.arbitrary _
  exact T.not_dvd_index (Nat.dvd_of_mul_dvd_mul_left hq.pos
    (h.trans (index_bound _ _ (i+1) q (elementary_torsion hn T.isPGroup i))))

end LieLattice

end LieVertices

end
end CommutingLifts
