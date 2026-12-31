module

public import CommutingLifts.LieVerticesSmallRegularVertex
public import CommutingLifts.LieVerticesGrid

/-!
# Nonzero local rings at all free elementary abelian subgroups

For several orbits, take the section of an equivariant grid.
At this section both matching factors have a surviving critical
flag, by the rooted basis and the positive subgroup cuts.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags Flags.Partition FlagAction MulAction Module
open scoped Flags.Complement Flags.Symmetry

namespace Bounds

variable {n p : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)} (grp : IsPGroup p P)

theorem positive_glue {D : Type} [Lattice D] [Fintype D] {l z r : D}
    (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Flags.Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Flags.Complement l z r, Rule l y.val)
    (C : ∀ y : Flags.Complement l z r, Rule y.val r)
    (y : Flags.Complement l z r) (ha : Nonempty (A y).cells) (hc : Nonempty (C y).cells) :
    Nonempty (Flags.Complement.glue hl hr anti A C).cells := by
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := hc
  exact ⟨Flags.Complement.factors hl hr anti A C ⟨y,a,b⟩⟩

include grp in
theorem positive_above (hs : Supported P (Letter n) p) (u : Letter n)
    (y : Sections P (Letter n)) :
    ∃ r : Rule y.val ⊤, r.Single (Chart.rank p ((Partition.chart u y).sub y.val)) ∧
      Nonempty r.cells := by
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := hs.1 }
  obtain ⟨a,ha⟩ := grp.exists_card_eq
  have hm : ((Partition.chart u y).sub y.val).index = p^a := by
    change (block u y.val).index = _
    have hst : stabilizer P u = ⊥ := by
      apply le_bot_iff.mp
      intro g hg
      exact Subgroup.mem_bot.mpr (hs.2.2 g u (mem_stabilizer_iff.mp hg))
    rw [stabilizer_block,hst,Subgroup.index_bot,ha]
  exact positive_chart (Partition.chart u y) grp hs.2.1 hm

include grp in
theorem supported_flags (hs : Supported P (Letter n) p) (u : Letter n) :
    ∃ r : Rule (⊥ : Inv P (Letter n)) ⊤, r.Single (degree p P u) ∧ Nonempty r.cells := by
  obtain ⟨B⟩ := Normal.Grid.exists_grid hs
  obtain ⟨t,h₁,h₂,_⟩ := rooted_basis (Partition.label P u)
  let A := fun y : Sections P (Letter n) =>
    Send.rule (lower y) (minimum y) (maximum y) (full y) t
  choose C hC using positive_above grp hs u
  have hl : ⊥ ≤ orbitPart P (Letter n) := bot_le
  refine ⟨Flags.Complement.glue hl le_top transverse_anti A C,?_,?_⟩
  · let m : ℤ := (Fintype.card (Index P (Letter n)) : ℤ) - 1
    apply Flags.Complement.concentration hl le_top transverse_anti A C (fun _ => m)
    · exact fun y => Send.single (lower y) (minimum y) (maximum y) (full y) t h₁
    · intro y
      have he : degree p P u - m = Chart.rank p ((Partition.chart u y).sub y.val) := by
        change m + Chart.rank p (stabilizer P u) - m = Chart.rank p (block u y.val)
        rw [stabilizer_block]
        abel
      rw [he]
      exact (hC y).1
  · have ha' (y : Sections P (Letter n)) : Nonempty (A y).cells := by
      apply Fintype.card_pos_iff.mp
      unfold A
      rw [← Fintype.card_congr (Send.biject (lower y) (minimum y) (maximum y) (full y) t),h₂]
      exact Nat.factorial_pos _
    exact positive_glue hl le_top transverse_anti A C B.slice (ha' _) (hC _).2

open Flags.Symmetry

variable (K : Type) [Field K] [CharP K p]

theorem supported_nonzero (hs : Supported P (Letter n) p) (hn : 1 ≤ n) :
    Nontrivial (localRep K grp).asModule := by
  let u : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨r,hr,hc⟩ := supported_flags grp hs u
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
