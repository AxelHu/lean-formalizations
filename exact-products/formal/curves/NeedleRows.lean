import NeedleBuckets
import GoalSpacing
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace FlagRecovery.Curve.Grid
open Set Real Filter


/-! A target can ask for one ordinate on each row. The number of
distinct requests stays within a constant times the number of targets. -/

def sourceRow (n j : ℕ) := (Finset.range (targets n)).image (source n j)
def sites (n : ℕ) := grid n ∪ (Finset.range (rows n)).biUnion (sourceRow n)

theorem per_bucket {n j k : ℕ} (h : 3 ≤ n) (kn : k ≤ n)
    (l : (k:ℝ) ≤ rowParam n j) (u : rowParam n j ≤ k+1) (d : ℤ) :
    (((Finset.range (targets n)).filter fun i => bucket n k i = d).image
      (source n j)).card ≤ 70*2^(n-k) := by
  let S := (Finset.range (targets n)).filter fun i => bucket n k i = d
  change (S.image (source n j)).card ≤ _
  rcases S.eq_empty_or_nonempty with emp | ⟨t,ht⟩
  · simp [emp]
  let c := ordinate n j t
  let R : ℤ := 34*2^(n-k)
  let A := Finset.Icc (c-R) (c+R)
  have sub : S.image (source n j) ⊆ A.image (fun v => (16*(j:ℤ),v)) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have e := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp ht).2.symm
    have z := abs_le.mp (compress h kn l u e)
    refine Finset.mem_image.mpr ⟨ordinate n j i, Finset.mem_Icc.mpr ?_,rfl⟩
    unfold c R
    omega
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  have p : 0 < (2:ℤ)^(n-k) := by positivity
  unfold A R
  rw [Int.card_Icc]
  have eq : (2:ℤ)^(n-k) = ↑((2:ℕ)^(n-k)) := by push_cast; rfl
  omega

theorem row_size {n j : ℕ} (h : 3 ≤ n) (row : j < rows n) :
    (sourceRow n j).card ≤ 70*2^n := by
  obtain ⟨k,kn,l,u⟩ := choose_depth row
  let D := Finset.Ico (0:ℤ) (2^k)
  let group := fun d => ((Finset.range (targets n)).filter
    fun i => bucket n k i = d).image (source n j)
  have sub : sourceRow n j ⊆ D.biUnion group := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨bucket n k i,
      Finset.mem_Ico.mpr (bucket_range (Finset.mem_range.mp hi) k),
      Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,rfl⟩⟩
  have count : D.card = 2^k := by
    unfold D
    rw [Int.card_Ico,sub_zero]
    have eq : (2:ℤ)^k = ↑((2:ℕ)^k) := by push_cast; rfl
    rw [eq, Int.toNat_natCast]
  calc
    _ ≤ (D.biUnion group).card := Finset.card_le_card sub
    _ ≤ ∑ d ∈ D, (group d).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ D, 70*2^(n-k) :=
      Finset.sum_le_sum fun _ _ => per_bucket h kn l u _
    _ = 70*2^n := by
      rw [Finset.sum_const,smul_eq_mul,count,mul_left_comm,← pow_add,
        Nat.add_sub_of_le kn]

theorem site_count {n : ℕ} (h : 3 ≤ n) :
    (sites n).card ≤ 71*targets n := by
  have b : ((Finset.range (rows n)).biUnion (sourceRow n)).card ≤ 70*targets n := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (rows n), 70*2^n :=
        Finset.sum_le_sum fun _ hj => row_size h (Finset.mem_range.mp hj)
      _ = _ := by
        rw [Finset.sum_const,smul_eq_mul,Finset.card_range,targets]
        ring
  unfold sites
  apply (Finset.card_union_le _ _).trans
  rw [grid_card]
  omega

theorem grid_sites (n : ℕ) : grid n ⊆ sites n := Finset.subset_union_left

theorem source_mem {n j i : ℕ} (r : j < rows n) (hi : i < targets n) :
    source n j i ∈ sites n :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr r,
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩)

end FlagRecovery.Curve.Grid
