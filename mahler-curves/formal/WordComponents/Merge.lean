import WordComponents.Fair

/-! Merge just two complete words. The exact loss is independent of
which two words are used. -/

noncomputable section
namespace WordComponents
open Real Finset MahlerCurves
open scoped Classical
variable {Ω α β γ : Type*} [Fintype Ω] {p : Ω → ℝ}

def merge (u v x : Ω) := if x = v then u else x

omit [Fintype Ω] in
theorem merge_cases {u v x y : Ω} (h : merge u v x = merge u v y) :
    x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold merge at h
  split_ifs at h <;> grind

theorem merge_mass {u v : Ω} (hne : u ≠ v) :
    mass fair (merge u v) u = 2 * fair u := by
  have he : cell univ (merge u v) u = {u,v} := by
    ext i
    simp [merge]
    grind
  rw [mass,he,sum_pair hne]
  exact (two_mul (fair u)).symm

theorem merge_loss [Nonempty Ω] {u v : Ω} (hne : u ≠ v) :
    2 * fair u * log 2 ≤ info (id : Ω → Ω) - info (merge u v) := by
  let d := fun x => fair x * -log (mass fair id (id x)) -
    fair x * -log (mass fair (merge u v) (merge u v x))
  have hd (x) (hx : merge u v x = u) : d x = fair u * log 2 := by
    have ht : fair x = fair u := rfl
    unfold d
    rw [id_eq,hx,fair_single,merge_mass hne,log_mul (by norm_num) (fair_pos u).ne',ht]
    ring
  have hu := hd u (by simp [merge,hne])
  have hv := hd v (by simp [merge])
  have hh : 2 * fair u * log 2 = ∑ x ∈ ({u,v} : Finset Ω), d x := by
    rw [sum_pair hne,hu,hv]
    ring
  unfold info entropy
  rw [← sum_sub_distrib,hh]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro i _ _
  change 0 ≤ d i
  have he : fair i ≤ mass fair (merge u v) (merge u v i) := fair_law.le_mass _ _
  unfold d
  rw [id_eq,fair_single,← mul_sub]
  exact mul_nonneg (fair_pos i).le (sub_nonneg.mpr (neg_le_neg (log_le_log (fair_pos i) he)))

end WordComponents
