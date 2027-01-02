import WHFromAvg

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

def reduced (b C x : ℝ) : ℝ := max (w.omegaFn (b*x) - C) 0

lemma reduced_nonneg (b C x : ℝ) : 0 ≤ w.reduced b C x := le_max_right _ _

lemma reduced_zero {b C x : ℝ} (h : w.omegaFn (b*x) ≤ C) : w.reduced b C x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

lemma reduced_le {b C x : ℝ} (hC : 0 ≤ C) : w.reduced b C x ≤ w.omegaFn (b*x) :=
  max_le (sub_le_self _ hC) (w.omega_nonneg _)

/-- Reducing by a large constant leaves arbitrarily little cost at any
    fixed test point. The estimate is uniform over all partial averages. -/
theorem eventually_reduced {t b e : ℝ} (ht : 0 < t) (hb : 0 < b) (he : 0 < e) :
    ∀ᶠ C in atTop, ∀ n, avg (w.reduced b C) t n ≤ e := by
  let f (j : ℕ) := w.omegaFn (2^j*(b*t)) * (1/2:ℝ)^(j+1)
  have hf : Summable f := w.avg_summable (mul_pos hb ht)
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add f).eventually_lt_const he).exists
  filter_upwards [eventually_ge_atTop (w.omegaFn (2^N*(b*t)))] with C hC
  have hc := (w.omega_nonneg _).trans hC
  have hz (m : ℕ) (hm : m ≤ N) : avg (w.reduced b C) t m = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (Nat.le_of_lt (mem_range.mp hi)).trans hm
    have hu : w.omegaFn (b*(2^i*t)) ≤ C := by
      apply le_trans _ hC
      apply w.omega_mono (fun _ => le_rfl) (by positivity)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi')
        (mul_pos hb ht).le
    rw [w.reduced_zero hu, zero_mul]
  intro n
  rcases le_total n N with h|h
  · rw [hz n h]
    exact he.le
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [avg, sum_range_add]
  change avg (w.reduced b C) t N + _ ≤ _
  rw [hz N le_rfl, zero_add]
  have hs : Summable fun i => f (i+N) := (summable_nat_add_iff N).mpr hf
  have hpos (i : ℕ) : 0 ≤ f i := mul_nonneg (w.omega_nonneg _) (by positivity)
  apply le_trans _ (hs.sum_le_tsum (range m) (fun i _ => hpos _ ) |>.trans hN.le)
  apply sum_le_sum
  intro i _
  unfold f
  rw [Nat.add_comm i N, ← mul_left_comm b]
  exact mul_le_mul_of_nonneg_right (w.reduced_le hc) (by positivity)

end Weight

namespace Selection

def scale (l : ℕ) : ℝ := (l:ℝ)+1
def budget (l : ℕ) : ℝ := (1/2:ℝ)^(l+1)
lemma scale_pos (l : ℕ) : 0 < scale l := by unfold scale; positivity
lemma scale_mono : Monotone scale :=
  fun _ _ h => add_le_add_left (Nat.cast_le.mpr h) _

structure Allowance (A : ℕ → Weight) (r : ℕ → ℕ) (t c : ℕ → ℝ) : Prop where
  positive : ∀ l, 0 ≤ c l
  inactive : ∀ l, ∀ x, 0 < x → x ≤ scale l → (A l).reduced (scale l) (c l) x = 0
  charge : ∀ l k, r k < l → ∀ n, avg ((A l).reduced (scale l) (c l)) (t k) n ≤ budget l

/-- One table of penalties works for every test simultaneously. -/
theorem penalties (A : ℕ → Weight) {r : ℕ → ℕ} {t : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (ht : ∀ k, 0 < t k) :
    ∃ c, Allowance A r t c := by
  have h (l : ℕ) :
      ∃ C : ℝ, (A l).omegaFn (scale l * scale l) ≤ C ∧
        ∀ k, r k < l → ∀ n, avg ((A l).reduced (scale l) C) (t k) n ≤ budget l := by
    obtain ⟨m,hm⟩ := (eventually_atTop.1 (tendsto_atTop.1 hr l))
    have he : ∀ᶠ C in atTop, ∀ k ∈ range m, ∀ n,
        avg ((A l).reduced (scale l) C) (t k) n ≤ budget l := by
      rw [eventually_all_finset]
      exact fun k _ => (A l).eventually_reduced (ht k) (scale_pos _)
        (by unfold budget; positivity)
    obtain ⟨C,hC,hc⟩ := ((eventually_ge_atTop ((A l).omegaFn (scale l * scale l))).and he).exists
    refine ⟨C,hC, fun k hk => hc k (mem_range.mpr ?_)⟩
    exact lt_of_not_ge fun hmk => (not_le.mpr hk) (hm k hmk)
  choose c hc hc' using h
  refine ⟨c,fun l => ((A l).omega_nonneg _).trans (hc l), ?_,hc'⟩
  intro l x hx hxl
  apply (A l).reduced_zero
  exact ((A l).omega_mono (fun _ => le_rfl) (mul_pos (scale_pos l) hx)
    (mul_le_mul_of_nonneg_left hxl (scale_pos l).le)).trans (hc l)

end Selection

end MixedWhitney
