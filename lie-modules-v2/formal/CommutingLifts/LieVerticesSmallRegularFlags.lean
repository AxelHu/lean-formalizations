module

public import CommutingLifts.LieVerticesSmallPositiveChart
public import CommutingLifts.LieVerticesSmallOrbits

/-!
# Nonvanishing of the local model at a regular elementary abelian subgroup

For a single orbit the bottom relation itself is a transversal.
The subgroup matching therefore applies to the whole fixed
interval. A surviving cell detects nonzero Brauer endomorphisms.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags Flags.Partition FlagAction MulAction Module
open scoped Flags.Complement Flags.Symmetry

namespace Bounds

variable {n p : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)}

omit [Fact p.Prime] in
theorem orbit_top (hs : Supported P (Letter n) p) (ha : Nat.card P = n) :
    orbitPart P (Letter n) = ⊤ := by
  have h := (FreeAction.orbit_product hs).trans ha.symm
  have ht : Nat.card (Index P (Letter n)) = 1 :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans (mul_one _).symm)
  rw [Nat.card_eq_fintype_card] at ht
  have hu := Fintype.card_le_one_iff_subsingleton.mp ht.le
  apply top_le_iff.mp
  intro x y _
  exact (label_iff x y).mp (hu.elim (Partition.label P x) (Partition.label P y))

variable (grp : IsPGroup p P)

include grp in
theorem positive_flags (hs : Supported P (Letter n) p) (ha : Nat.card P = n) :
    ∃ (j : ℤ) (r : Rule (⊥ : Inv P (Letter n)) ⊤), r.Single j ∧ Nonempty r.cells := by
  have hn : 1 ≤ n := ha ▸ (Nat.card_pos (α := P))
  let u : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let y : Sections P (Letter n) := ⟨⊥,by simp [orbit_top hs ha]⟩
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := hs.1 }
  obtain ⟨a,h⟩ := grp.exists_card_eq
  have hm : ((Partition.chart u y).sub y.val).index = p^a := by
    change (block u y.val).index = _
    have hst : stabilizer P u = ⊥ := by
      apply le_bot_iff.mp
      intro g hg
      exact Subgroup.mem_bot.mpr (hs.2.2 g u (mem_stabilizer_iff.mp hg))
    rw [stabilizer_block,hst,Subgroup.index_bot,h]
  obtain ⟨r,hr,hc⟩ := positive_chart (Partition.chart u y) grp hs.2.1 hm
  exact ⟨_,r,hr,hc⟩

open Flags.Symmetry

variable (K : Type) [Field K] [CharP K p]

theorem local_nonzero (hs : Supported P (Letter n) p) (ha : Nat.card P = n) :
    Nontrivial (localRep K grp).asModule := by
  obtain ⟨_,r,hr,hc⟩ := positive_flags grp hs ha
  let m := restricted_matching K r hr
  let e := m.coords (fun i j => homogeneous K i.val j.val)
    (restricted_square grp (matrix (G := Sn n) K) (square K _ _))
  let b : r.cells ≃ {i // m.Critical i} := (r.select K hr).symm.trans
    ((Symmetry.fixed P (Setoid (Letter n))).subtypeEquiv (fun j =>
      ((r.matching K hr).transfer_critical (Symmetry.fixed P (Setoid (Letter n)))
        (restriction_grade P) (fixed_matrix P K) j).symm))
  let : Nonempty {i // m.Critical i} := b.nonempty_congr.mp hc
  exact ((localRep K grp).asModuleEquiv.trans e).symm.injective.nontrivial

end Bounds

end
end CommutingLifts.LieVertices.Small
