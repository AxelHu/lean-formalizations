module

public import CommutingLifts.LieVerticesSmallSections
public import CommutingLifts.LieVerticesSmallStair

/-!
# A bound for the size of the actual local model

The estimate uses the same matching as in the vanishing theorem.
Only upper bounds on the numbers of complements and transversals
are needed. No representation-theoretic description of the
building cohomology is used.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags Flags.Partition FlagAction MulAction Module
open scoped Flags.Complement Flags.Symmetry

namespace Bounds

variable {n p a : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)} (grp : IsPGroup p P)

include grp in
theorem cells_bound (u : Letter n) (h : Supported P (Letter n) p) (ha : Nat.card P = p^a) :
    ∃ r : Rule (⊥ : Inv P (Letter n)) ⊤, r.Single (degree p P u) ∧
      Fintype.card r.cells ≤ Nat.card P ^ (Nat.card (Index P (Letter n)) - 1) *
        ((Nat.card (Index P (Letter n)) - 1).factorial * stair p a) := by
  obtain ⟨t,h₁,h₂,_⟩ := rooted_basis (Partition.label P u)
  let A := fun y : Sections P (Letter n) =>
    Send.rule (lower y) (minimum y) (maximum y) (full y) t
  have hm (y : Sections P (Letter n)) : ((Partition.chart u y).sub y.val).index = p^a := by
    change (block u y.val).index = _
    have hst : stabilizer P u = ⊥ := by
      apply le_bot_iff.mp
      intro g hg
      exact Subgroup.mem_bot.mpr (h.2.2 g u (mem_stabilizer_iff.mp hg))
    rw [stabilizer_block,hst,Subgroup.index_bot,ha]
  choose B hB using fun y => chart_bound (Partition.chart u y) grp (hm y)
  have hl : ⊥ ≤ orbitPart P (Letter n) := bot_le
  refine ⟨Flags.Complement.glue hl le_top transverse_anti A B,?_,?_⟩
  · let m : ℤ := (Fintype.card (Index P (Letter n)) : ℤ) - 1
    apply Flags.Complement.concentration hl le_top transverse_anti A B (fun _ => m)
    · exact fun y => Send.single (lower y) (minimum y) (maximum y) (full y) t h₁
    · intro y
      have he : degree p P u - m = Chart.rank p ((Partition.chart u y).sub y.val) := by
        change m + Chart.rank p (stabilizer P u) - m = Chart.rank p (block u y.val)
        rw [stabilizer_block]
        abel
      rw [he]
      exact (hB y).1
  · have hc (y : Sections P (Letter n)) :
        Fintype.card (A y).cells = (Nat.card (Index P (Letter n))-1).factorial := by
      unfold A
      rw [← Fintype.card_congr (Send.biject (lower y) (minimum y) (maximum y) (full y) t),h₂,
        Nat.card_eq_fintype_card]
    exact (glue_bound hl le_top transverse_anti A B hc (fun y => (hB y).2)).trans
      (Nat.mul_le_mul_right _ (sections_bound h u))

open Flags.Symmetry

variable (K : Type) [Field K] [CharP K p]

theorem local_bound (hn : 1 ≤ n) (h : Supported P (Letter n) p) (ha : Nat.card P = p^a) :
    finrank K (localRep K grp).asModule ≤ Nat.card P ^ (Nat.card (Index P (Letter n)) - 1) *
        ((Nat.card (Index P (Letter n)) - 1).factorial * stair p a) := by
  let u : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨r,hr,hc⟩ := cells_bound grp u h ha
  let m := restricted_matching K r hr
  let e := m.coords (fun i j => homogeneous K i.val j.val)
    (restricted_square grp (matrix (G := Sn n) K) (square K _ _))
  let b : r.cells ≃ {i // m.Critical i} := (r.select K hr).symm.trans
    ((Symmetry.fixed P (Setoid (Letter n))).subtypeEquiv (fun j =>
      ((r.matching K hr).transfer_critical (Symmetry.fixed P (Setoid (Letter n)))
        (restriction_grade P) (fixed_matrix P K) j).symm))
  exact le_of_eq_of_le (((localRep K grp).asModuleEquiv.trans e).finrank_eq.trans
    ((finrank_pi _).trans (Fintype.card_congr b.symm))) hc

end Bounds

end
end CommutingLifts.LieVertices.Small
