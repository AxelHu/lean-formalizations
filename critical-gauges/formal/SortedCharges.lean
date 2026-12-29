import SelectedLimit
import Mathlib.Data.Fin.Tuple.Sort

/-! Identify the bill at the last paid side with the minimum of the
linear prices. No choice of a consistent ordering in a tied block. -/
noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure Filter Topology Set
namespace Critical.Selected

variable {d : ℕ}

def weight (q : Fin d) (θ : ℝ) (i : Fin d) :=
  if i < q then (1 : ℝ) else if i = q then θ else 0

def level (q : Fin d) (θ : ℝ) := ∑ i, weight q θ i

def pay (q : Fin d) (θ : ℝ) (v : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :=
  ∑ i, weight q θ i * v (σ i)

def lastSide (q : Fin d) (v : Fin d → ℝ) := v (Tuple.sort v q)

theorem level_pos (q : Fin d) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) 1) :
    0 < level q θ := by
  apply Finset.sum_pos'
  · intro i _
    unfold weight; split_ifs <;> linarith [ht.1]
  · exact ⟨q,Finset.mem_univ _,by simpa [weight] using ht.1⟩

theorem dual_identity (q : Fin d) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) 1) (v : Fin d → ℝ) :
    IsLeast (pay q θ v '' univ)
      (level q θ * lastSide q v - excess v (lastSide q v)) := by
  let x := lastSide q v
  have diff (σ : Equiv.Perm (Fin d)) :
      level q θ * x - pay q θ v σ = ∑ i, weight q θ i * (x - v (σ i)) := by
    simp only [level,pay,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  have splitCost (σ : Equiv.Perm (Fin d)) :
      excess v x = ∑ i, max 0 (x - v (σ i)) :=
    (Equiv.sum_comp σ fun i => max 0 (x-v i)).symm
  constructor
  · let σ := Tuple.sort v
    refine ⟨σ,mem_univ _,eq_sub_iff_add_eq.mpr ?_⟩
    have eq : level q θ * x - pay q θ v σ = excess v x := by
      rw [diff,splitCost σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy i q with h|rfl|h
      · have le : v (σ i) ≤ x := Tuple.monotone_sort v h.le
        rw [weight,if_pos h,one_mul,max_eq_right (sub_nonneg.mpr le)]
      · simp [x,lastSide,σ]
      · have le : x ≤ v (σ i) := Tuple.monotone_sort v h.le
        rw [weight,if_neg h.not_gt,if_neg h.ne',zero_mul,max_eq_left (sub_nonpos.mpr le)]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp eq).symm
  · rintro _ ⟨σ,_,rfl⟩
    have le : level q θ * x - pay q θ v σ ≤ excess v x := by
      rw [diff,splitCost σ]
      refine Finset.sum_le_sum fun i _ => ?_
      have w : weight q θ i ∈ Icc (0:ℝ) 1 := by
        unfold weight; split_ifs <;> exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rcases le_total 0 (x-v (σ i)) with h|h
      · exact (mul_le_of_le_one_left h w.2).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos w.1 h).trans (le_max_left _ _)
    exact sub_le_comm.mp le

theorem sorted_speed (q : Fin d) {v : ℕ → Fin d → ℝ} {a : Fin d → ℝ}
    (h : ∀ i, Tendsto (fun n : ℕ => v n i / n) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => lastSide q (v n) / n) atTop (𝓝 (lastSide q a)) := by
  have stable : ∀ᶠ n in atTop, ∀ i j, a i < a j → v n i < v n j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : a i < a j
    · obtain ⟨b,ib,bj⟩ := exists_between hij
      filter_upwards [(h i).eventually (gt_mem_nhds ib),(h j).eventually (lt_mem_nhds bj),
        eventually_gt_atTop 0] with n ni nj pos _
      have hn := ni.trans nj
      exact (div_lt_div_iff_of_pos_right (by exact_mod_cast pos : (0:ℝ) < n)).mp hn
    · exact Eventually.of_forall fun _ l => False.elim (hij l)
  refine tendsto_def.mpr fun U hU => ?_
  have hit : ∀ᶠ n : ℕ in atTop, ∀ i, a i = lastSide q a → v n i / n ∈ U := by
    apply eventually_all.mpr
    intro i
    by_cases eq : a i = lastSide q a
    · exact ((h i).eventually (show ∀ᶠ t in 𝓝 (a i), t ∈ U from eq.symm ▸ hU)).mono
        fun _ ht _ => ht
    · exact Eventually.of_forall fun _ e => False.elim (eq e)
  filter_upwards [stable,hit] with n hn he
  have m : Monotone (a ∘ Tuple.sort (v n)) := by
    intro i j hij
    by_contra! fail
    exact (Tuple.monotone_sort (v n) hij).not_gt (hn _ _ fail)
  exact he _ (congrFun (Tuple.unique_monotone m (Tuple.monotone_sort a)) q)

end Critical.Selected
