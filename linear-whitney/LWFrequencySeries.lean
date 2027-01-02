import LWCommonTests

/-!
Convergence of the polynomial expansion of the shifted real waves in each
input step.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section WaveJets

open Real
open scoped ContDiff

lemma wave_all (p : ℕ) (ξ : ℝ) :
    ∀ k x, HasDerivAt (wave p ξ k) (wave p ξ (k+1) x) x := by
  intro k x
  have h := (((((hasDerivAt_id' x).const_mul ξ).add_const ((k:ℝ)*(Real.pi/2))).sub_const
    ((p:ℝ)*(Real.pi/2))).cos).const_mul (ξ^k)
  convert h using 1
  unfold wave
  rw [Nat.cast_succ, pow_succ,
    show ξ*x + ((k:ℝ)+1)*(Real.pi/2) - p*(Real.pi/2) =
      ξ*x + k*(Real.pi/2) - p*(Real.pi/2) + Real.pi/2 by ring, cos_add_pi_div_two]
  ring

def waveJet (p : ℕ) (ξ : ℝ) (j : ℕ) := wave p ξ j 0

lemma waveJet_eq (p : ℕ) (ξ : ℝ) (j : ℕ) :
    waveJet p ξ j = phase p j * ξ^j := by
  unfold waveJet wave phase
  rw [mul_zero,zero_add,mul_comm]

lemma wave_cost (w : Weight) {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) (j : ℕ) :
    ξ^j ≤ exp (w.omegaFn (ξ/b))*b^j*w.M j := by
  have h := exp_omega w (div_pos hξ hb) j
  rw [div_pow,div_le_iff₀ (pow_pos hb _),mul_right_comm] at h
  exact h

theorem wave_core (m : ℕ → Weight) {ξ : ℝ} (hξ : 0 < ξ) (p : ℕ) :
    Core m (wave p ξ 0) ∧ jet (wave p ξ 0) = waveJet p ξ := by
  obtain ⟨hs,he⟩ := rows_smooth (wave_all p ξ)
  refine ⟨Core.of_global hs ?_,?_⟩
  · intro k b hb
    refine ⟨_,exp_pos ((m k).omegaFn (ξ/b)),?_⟩
    intro j x
    rw [he,wave,abs_mul,abs_of_pos (pow_pos hξ j)]
    exact (mul_le_of_le_one_right (pow_pos hξ j).le (abs_cos_le_one _)).trans
      (wave_cost _ hb hξ j)
  · funext j
    rw [jet,he]
    rfl

def removed (p : ℕ) (ξ : ℝ) (s : Finset ℕ) : ℕ → ℝ → ℝ :=
  fun j x => wave p ξ j x - ∑ k ∈ s, waveJet p ξ k * spike k 1 j x

lemma removed_deriv (p : ℕ) (ξ : ℝ) (s : Finset ℕ) (j : ℕ) (x : ℝ) :
    HasDerivAt (removed p ξ s j) (removed p ξ s (j+1) x) x := by
  apply (wave_all p ξ j x).sub
  apply HasDerivAt.fun_sum
  intro k _
  have h := smooth_derivative (spike_all k 1).1 j x
  rw [(spike_all k 1).2,(spike_all k 1).2] at h
  exact h.const_mul _

lemma removed_origin (p : ℕ) (ξ : ℝ) (s : Finset ℕ) :
    jet (removed p ξ s 0) =
      waveJet p ξ - ∑ k ∈ s, waveJet p ξ k • unitJet k := by
  funext j
  rw [jet,(rows_smooth (removed_deriv p ξ s)).2 j,removed,Pi.sub_apply,Finset.sum_apply]
  simp only [spike_zero,Pi.smul_apply, smul_eq_mul,unitJet,waveJet]

lemma removed_zero (p : ℕ) (ξ : ℝ) {n j : ℕ} (hj : j < n) :
    removed p ξ (range n) j 0 = 0 := by
  simp [removed,spike_zero,mul_ite, Finset.mem_range,hj,waveJet]

lemma removed_high (p : ℕ) (ξ : ℝ) {n j : ℕ} (hj : n ≤ j) (x : ℝ) :
    removed p ξ (range n) j x = wave p ξ j x := by
  rw [removed,sub_eq_self]
  apply sum_eq_zero
  intro k hk
  rw [spike, if_neg (not_le.mpr ((mem_range.mp hk).trans_le hj)),mul_zero]

end WaveJets

section WaveDecay

open Real

theorem symmetric_prefix {G : ℕ → ℝ → ℝ} {n j : ℕ} {b : ℝ}
    (hg : ∀ i x, HasDerivAt (G i) (G (i+1) x) x)
    (hz : ∀ i < n, G i 0 = 0) (hb : ∀ t, |G n t| ≤ b)
    (hj : j ≤ n) (x : ℝ) :
    |G j x| ≤ b * mon |x| (n-j) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact prefix_abs hx (fun i t _ => hg i t) hz (fun t _ => hb t) hj
  let F := fun i y => (-1:ℝ)^i * G i (-y)
  have hf : Tower F (-x) := by
    intro i t _
    have h := ((hg i (-t)).comp t (hasDerivAt_id' t).neg).const_mul ((-1:ℝ)^i)
    unfold F
    convert h using 1
    rw [pow_succ]
    ring
  have ha (i : ℕ) (y : ℝ) : |F i y| = |G i (-y)| := by simp [F,abs_mul]
  have h0 (i : ℕ) (hi : i < n) : F i 0 = 0 := by simp [F,hz i hi]
  have hn (t : ℝ) (_ : t ∈ Icc 0 (-x)) : |F n t| ≤ b := by rw [ha];exact hb _
  have h := prefix_abs (neg_nonneg.mpr hx) hf h0 hn hj
  rw [ha,neg_neg] at h
  rwa [abs_of_nonpos hx]

lemma analytic_loss {ξ R x : ℝ} {n j : ℕ} (hξ : 0 < ξ) (hx : |x| ≤ R) (hj : j ≤ n) :
    ξ^n * mon |x| (n-j) ≤ exp (2*ξ*R) * (2*ξ)^j * (1/2:ℝ)^n := by
  have hle := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*ξ)
  have he := (pow_div_factorial_le_exp _ (by positivity : 0 ≤ 2*ξ*|x|) (n-j)).trans
    (exp_le_exp.mpr hle)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2*ξ)^j)) (by positivity))
  unfold mon
  have hf : (2*ξ)^(n-j)*(2*ξ)^j*(1/2:ℝ)^n = ξ^n := by
    rw [← pow_add, Nat.sub_add_cancel hj,← mul_pow]
    congr 1
    ring
  rw [mul_pow (2*ξ),← hf]
  exact le_of_eq (by ring)

theorem removed_bound {ξ R x : ℝ} (hξ : 0 < ξ) (hx : |x| ≤ R) (p n j : ℕ) :
    |removed p ξ (range n) j x| ≤ exp (2*ξ*R) * (2*ξ)^j * (1/2:ℝ)^n := by
  have hu (i : ℕ) (hi : n ≤ i) (t : ℝ) :
      |removed p ξ (range n) i t| ≤ ξ^i := by
    rw [removed_high p ξ hi, wave,abs_mul,abs_of_pos (pow_pos hξ i)]
    exact mul_le_of_le_one_right (pow_pos hξ i).le (abs_cos_le_one _)
  rcases le_total j n with hj|hj
  · exact (symmetric_prefix (removed_deriv p ξ (range n)) (fun _ => removed_zero p ξ)
      (hu n le_rfl) hj x).trans (analytic_loss hξ hx hj)
  apply (hu j hj x).trans
  have hr := (abs_nonneg _).trans hx
  have he := one_le_exp (by positivity : 0 ≤ 2*ξ*R)
  calc
    ξ^j = 1*(2*ξ)^j*(1/2:ℝ)^j := by rw [one_mul,← mul_pow];congr 1;ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by positivity) (by positivity)

end WaveDecay

section PowerSum

lemma geometric_error {a : ℕ → ℝ} {b H : ℝ} (hH : 0 ≤ H)
    (he : ∀ n : ℕ, |b - ∑ k ∈ range n, a k| ≤ H*(1/2:ℝ)^n) :
    HasSum a b := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hb (n : ℕ) : ‖a n‖ ≤ 2*H*(1/2:ℝ)^n := by
    have h := he (n+1)
    rw [sum_range_succ,pow_succ] at h
    have hn := he n
    have hm : 0 ≤ H*(1/2:ℝ)^n := by positivity
    rw [Real.norm_eq_abs]
    rw [abs_le] at h hn ⊢
    constructor <;> linarith only [h.1,h.2,hn.1,hn.2,hm]
  have ha : Summable (fun n => ‖a n‖) :=
    (hs.mul_left (2*H)).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  apply (hasSum_iff_tendsto_nat_of_summable_norm ha).mpr
  have h0 : Tendsto (fun n : ℕ => H*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.tendsto_atTop_zero.const_mul H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm,Real.dist_eq]
  exact (he n).trans_lt hn

end PowerSum

section CoreSeries

open Real

/-- The remainder tends to zero geometrically in *every* fixed input
step on every compact interval. -/
theorem removed_window (v : Weight) {ξ R b : ℝ} (hb : 0 < b)
    (hξ : 0 < ξ) (p n : ℕ) :
    Window v (removed p ξ (range n) 0) R b
      (exp (2*ξ*R)*exp (v.omegaFn (2*ξ/b))*(1/2:ℝ)^n) := by
  intro j x hx
  rw [(rows_smooth (removed_deriv p ξ (range n))).2]
  apply (removed_bound hξ hx p n j).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wave_cost v hb (by positivity : 0 < 2*ξ) j)
      (exp_pos (2*ξ*R)).le) (by positivity : 0 ≤ (1/2:ℝ)^n)).trans_eq
  ring

theorem removed_core (m : ℕ → Weight) {ξ : ℝ} (hξ : 0 < ξ) (p n : ℕ) :
    Core m (removed p ξ (range n) 0) := by
  refine ⟨(rows_smooth (removed_deriv p ξ _)).1,?_⟩
  intro k R b _ hb
  exact ⟨_,by positivity,removed_window (m k) (R := R) hb hξ p n⟩

variable {m : ℕ → Weight} {T : Response m} {v u : Weight} {b a : ℝ}

theorem Response.truncate (T : Response m) (p n j : ℕ) (ξ x : ℝ) :
    T.T (jet (removed p ξ (range n) 0)) j x = T.T (waveJet p ξ) j x -
      ∑ k ∈ range n, phase p k * T.T (unitJet k) j x * ξ^k := by
  rw [removed_origin,map_sub,map_sum,Pi.sub_apply,Pi.sub_apply]
  congr 1
  rw [sum_apply,sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,waveJet_eq]
  ring

theorem Channel.series (h : Channel T v u b a) (p : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun k => phase p k * T.T (unitJet k) j x * ξ^k) (T.T (waveJet p ξ) j x) := by
  let C := exp (2*ξ*h.R)*exp (v.omegaFn (2*ξ/b))
  have hC : 0 < C := by unfold C; positivity
  have ha := h.apos
  have hB := h.Bpos
  have hu := u.M_pos j
  apply geometric_error (by positivity : 0 ≤ h.B*C*a^j*u.M j)
  intro n
  rw [← T.truncate]
  apply (h.bound _ (removed_core m hξ p n) (C*(1/2:ℝ)^n)
    (by positivity) (removed_window _ h.bpos hξ p n) j x hx).trans_eq
  ring

end CoreSeries

end MixedWhitney.Linear
