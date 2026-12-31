module
public import CommutingLifts.LieVerticesCatalogue

/-!
# Every supported rank, every primitive occurrence and the unconditional small-degree table
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace Catalogue
open Flags.Partition
open _root_.CommutingLifts.LieVertices.Small
variable {K ι : Type} [Field K] [Fintype ι] {n p t : ℕ}
    {P : Subgroup (Sn n)} (d : Parts K (Sn n) (lie K n) ι)
local notation "R" => GroupRing K t
local notation "A" => GroupRing K n

variable [hp : Fact p.Prime] [CharP K p]

open _root_.CommutingLifts.LieVertices.Regular

theorem classified (hn : 1 ≤ n) (s : Supported P (Letter n) p)
    (h : Nat.card (Index P (Letter n)) = t) : Nonempty (ListAt t P d) := by
  have grp : IsPGroup p P := fun g => ⟨1,by rw [pow_one,s.2.1]⟩
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : Nonempty (Index P (Letter n)) := ⟨Flags.Partition.label P x⟩
  have ht : 1 ≤ t := h ▸ Nat.card_pos (α := Index P (Letter n))
  let : Nonempty (Letter t) := ⟨⟨1,mem_Icc.mpr ⟨le_rfl,ht⟩⟩⟩
  let e : Index P (Letter n) ≃ Letter t := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,h]
    simp [Letter,Nat.card_Icc])
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let S : Sylow p (MulAut P) := Classical.arbitrary _
  obtain ⟨B⟩ := Normal.Grid.exists_grid s
  obtain ⟨D,a,_⟩ := Normal.local_slice grp s K e S B hn ht
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  let : FiniteDimensional K (localRep K grp).asModule :=
    Module.Finite.of_injective (localRep K grp).asModuleEquiv.toLinearMap
      (localRep K grp).asModuleEquiv.injective
  let : StablePowers (End K (localRep K grp).asModule) := StablePowers.finite_dimension K _
  obtain ⟨c⟩ := lie_model K grp hn
  obtain ⟨κ,fκ,⟨r⟩⟩ := c.refinement d
  exact ⟨{
    idx := Σ i, κ i
    finite := inferInstance
    small := row c d r a
    via := bijection c a d r
    label := _root_.CommutingLifts.LieVertices.Regular.label c d D
    agree := identified c a d r
    same := label_same c a d r }⟩

theorem row_at (hn : 1 ≤ n) (s : Supported P (Letter n) p)
    (h : Nat.card (Index P (Letter n)) = t) : Row K t (d.Occurs P) := by
  obtain ⟨a⟩ := classified d hn s h
  exact a.row

theorem full_table {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m)
    (hpm : ¬ p ∣ m) (hn : n = p^b*m) :
    Indecomposable A (Selected.projectiveFreePart d) ↔
      (b = 1 ∧ (m = 1 ∨ m = 2 ∨ m = 3)) ∨
      (1 < b ∧ ((p = 2 ∧ n = 4) ∨ (p = 2 ∧ n = 8) ∨ (p = 3 ∧ n = 9))) := by
  have h : 1 ≤ n := hn.symm ▸ Nat.mul_pos (pow_pos hp.out.pos _) hm
  exact rank_one_suffices d hb hm hpm hn (fun _ _ s ht => row_at d h s ht)

end Catalogue

end LieVertices

end
end CommutingLifts
