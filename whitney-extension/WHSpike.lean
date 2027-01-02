import WHBang
import WHTranslate
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

def spike (n : ℕ) (a : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if j ≤ n then a * mon x (n-j) else 0

lemma spike_zero (n : ℕ) (a : ℝ) (i : ℕ) :
    spike n a i 0 = if i = n then a else 0 := by
  rcases lt_trichotomy i n with hi|hi|hi
  · simp [spike, hi.le, mon, zero_pow (by omega : n-i ≠ 0), hi.ne]
  · simp [spike, hi, mon]
  · simp [spike, not_le.mpr hi, hi.ne']

lemma spike_mono (n : ℕ) (a : ℝ) (j : ℕ) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    |spike n a j t| ≤ |spike n a j T| := by
  by_cases hj : j ≤ n
  · have h0 := ht.1.trans ht.2
    simp only [spike, if_pos hj, abs_mul, abs_of_nonneg (mon_nonneg ht.1 _),
      abs_of_nonneg (mon_nonneg h0 _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold mon
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity)
  simp [spike,hj]

lemma spike_tower (n : ℕ) (a T : ℝ) : Tower (spike n a) T := by
  intro j t _
  change HasDerivAt (fun x => spike n a j x) _ t
  rcases lt_trichotomy j n with hj|hj|hj
  · let m := n-(j+1)
    simp only [spike, if_pos hj.le, if_pos (show j+1 ≤ n from hj), mon]
    rw [show n-j = m+1 by unfold m; omega]
    convert ((hasDerivAt_pow (m+1) t).div_const ((m+1).factorial : ℝ)).const_mul a using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    change a * (t^m / m.factorial) = _
    have hc : 0 < ((m+1:ℕ):ℝ) := by positivity
    field_simp
  · subst j
    simpa [spike,mon] using hasDerivAt_const t a
  · simpa [spike,not_le.mpr hj,show ¬j+1 ≤ n by omega] using hasDerivAt_const t (0:ℝ)

lemma spike_diff {G : ℕ → ℝ → ℝ} {T : ℝ} (ht : Tower G T) (n : ℕ) (a : ℝ) :
    Tower (fun j t => spike n a j t - G j t) T :=
  fun i t h => (spike_tower n a T i t h).sub (ht i t h)

lemma spike_nonneg (n j : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ spike n a j t := by
  unfold spike
  split
  · exact mul_nonneg ha (mon_nonneg ht _)
  exact le_rfl

lemma abs_difference (a b : ℝ) : |a-b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b

namespace Weight
variable (w : Weight)

lemma spike_max {h T : ℝ} (hh : 0 < h) (n : ℕ) (a : ℝ) :
    ∃ D ≥ (0:ℝ), Bounds w (spike n a) T D h ∧
      ∃ j ≤ n, D * (h^j * w.M j) = |spike n a j T| := by
  let c := fun i => |spike n a i T| / (h^i * w.M i)
  obtain ⟨j,hj,hi⟩ := exists_max_image (range (n+1)) c
    (nonempty_range_iff.mpr (by omega))
  have hm := w.M_pos j
  have hc : 0 ≤ c j := by unfold c; positivity
  refine ⟨c j,hc,?_,j,Nat.le_of_lt_succ (mem_range.mp hj),div_mul_cancel₀ _ (by positivity)⟩
  intro i t ht
  by_cases hn : i ≤ n
  · rw [mul_assoc]
    exact (spike_mono n a i ht).trans
      ((div_le_iff₀ (mul_pos (pow_pos hh i) (w.M_pos i))).mp
        (hi i (mem_range.mpr (by omega))))
  have hmi := w.M_pos i
  rw [spike, if_neg hn, abs_zero]
  positivity

end Weight

end MixedWhitney
