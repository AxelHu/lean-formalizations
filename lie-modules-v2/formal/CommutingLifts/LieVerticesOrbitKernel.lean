module
public import CommutingLifts.LieVerticesWeylModel
public import CommutingLifts.LieVerticesSmallRankOne
public import CommutingLifts.LieVerticesKernelNorm

/-!
# Counting the p-part of the kernel of the action on orbits
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
variable {n p : ℕ} {P : Subgroup (Sn n)}
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)


def inside (A : Subgroup (MulAut P)) : Subgroup (Weyl P) :=
  (onSlots P).ker ⊓ A.comap (linear s)

theorem inside_mem (A : Subgroup (MulAut P)) (g : Weyl P) :
    g ∈ inside s A ↔ onSlots P g = 1 ∧ linear s g ∈ A := Iff.rfl

theorem inside_slots (A : Subgroup (MulAut P)) : inside s A ≤ (onSlots P).ker :=
  inf_le_left

variable (B : Grid P (Letter n)) (a : Letter n) (A : Subgroup (MulAut P))

def inPair (g : inside s A) : Sections P (Letter n) × A :=
  (onSections P g.val B.slice,⟨linear s g.val,g.property.2⟩)

include a in
theorem pair_bijective : Function.Bijective (inPair s B A) := by
  constructor
  · intro g h eq
    apply Subtype.ext
    apply B.injective s a
    have ey := congrArg Prod.fst eq
    have eu := congrArg (fun m : Sections P (Letter n) × A => m.2.val) eq
    change onSections P g.val B.slice = onSections P h.val B.slice at ey
    change linear s g.val = linear s h.val at eu
    rw [Grid.triple,Grid.triple,ey,eu,(inside_mem s A _).mp g.property |>.1,
      (inside_mem s A _).mp h.property |>.1]
  · rintro ⟨y,v⟩
    obtain ⟨g,hg,hu,hv⟩ := B.realizes s a y v.val 1
    refine ⟨⟨g,(inside_mem s A g).mpr ⟨hv,hu.symm ▸ v.property⟩⟩,?_⟩
    exact Prod.ext hg (Subtype.ext hu)

include s in
theorem section_card (hn : 1 ≤ n) :
    Nat.card (Sections P (Letter n)) =
      Nat.card P ^ (Nat.card (Index P (Letter n)) - 1) := by
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨C⟩ := Grid.exists_grid s
  have h := Nat.card_congr (C.coordinates s x)
  rw [FreeAction.weyl_order s hn,Nat.card_prod,Nat.card_prod,Nat.card_perm,
    mul_left_comm] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos Nat.card_pos (Nat.factorial_pos _)) h.symm

theorem inside_order (hn : 1 ≤ n) :
    Nat.card (inside s A) =
      Nat.card P ^ (Nat.card (Index P (Letter n)) - 1) * Nat.card A := by
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨C⟩ := Grid.exists_grid s
  have h := Nat.card_congr (Equiv.ofBijective _ (pair_bijective s C x A))
  rwa [Nat.card_prod,section_card s hn] at h

variable [hp : Fact p.Prime] (S : Sylow p (MulAut P))

abbrev unipotent := inside s S.toSubgroup

include grp in
theorem unipotent_p (hn : 1 ≤ n) : IsPGroup p (unipotent s S) := by
  obtain ⟨i,hi⟩ := grp.exists_card_eq
  obtain ⟨j,hj⟩ := S.isPGroup.exists_card_eq
  apply IsPGroup.iff_card.mpr
  refine ⟨i * (Nat.card (Index P (Letter n)) - 1) + j,?_⟩
  rw [unipotent,inside_order s _ hn,hi,hj,pow_add,pow_mul]

variable (K : Type) [Field K] [CharP K p]

theorem unipotent_bound (hn : 1 ≤ n) :
    finrank K (localRep K grp).asModule ≤
      Nat.card (unipotent s S) * (Nat.card (Index P (Letter n)) - 1).factorial := by
  obtain ⟨a,ha⟩ := grp.exists_card_eq
  obtain ⟨b,hb⟩ := Bounds.stair_power p a
  have hd := Bounds.aut_divisor s ha
  rw [hb] at hd
  have hle := (hp.out.pow_dvd_iff_le_factorization (ne_of_gt Nat.card_pos)).mp hd
  refine (Bounds.local_bound grp K hn s ha).trans ?_
  rw [unipotent,inside_order s _ hn,S.card_eq_multiplicity,hb,mul_assoc,mul_comm _ (p^b)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos hle))

omit hp in
theorem sylow_count (hn : 1 ≤ n) :
    Nat.card (Weyl P) = S.toSubgroup.index *
      (Nat.card (unipotent s S) * Nat.card (Perm (Index P (Letter n)))) := by
  rw [FreeAction.weyl_order s hn,Nat.card_perm,unipotent,inside_order s _ hn,
    ← S.toSubgroup.index_mul_card]
  ac_rfl

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
