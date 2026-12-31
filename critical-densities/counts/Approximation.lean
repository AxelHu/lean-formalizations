import EntropyLimit
import Mathlib.Tactic.Positivity

/-! ### CountRefresh -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! h stands for half the log of the sample length. To control a
logarithmic test at level t we choose a number of fresh samples of
order n exp(-2s). For the finest scale the original density suffices. -/

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
  {q K h L t : ℝ}

structure Refresh (μ : Measure Ω) (f : Ω → ℝ) (q K L h : ℝ) : Prop where
  dimension : 1 ≤ q
  constant : 0 ≤ K
  shift : 0 ≤ L
  horizon : 0 ≤ h
  positive : ∀ x, 0 ≤ f x
  measurable : Measurable f
  finite : Integrable f μ
  mass : (∫ x, f x ∂μ) ≤ K
  tallest : ∀ x, f x ≤ exp (L + q*h) / 2
  replace : ∀ s : ℝ, 0 ≤ s → s ≤ h → ∃ g : Ω → ℝ, Integrable g μ ∧
    (∀ x, g x ≤ exp (L+q*s) / 2) ∧
    (∫ x, |f x - g x| ∂μ) ≤ K * (exp (-s) + exp (-(h/5)))

def rate (q : ℝ) := 1 / (5*q)

def allowance (q K L : ℝ) := 2*K * exp (rate q * L)

lemma rate_pos (hq : 1 ≤ q) : 0 < rate q :=
  div_pos one_pos (by linarith)

lemma large_enough (hK : 0 ≤ K) (hq : 1 ≤ q) (hL : 0 ≤ L) :
    K ≤ allowance q K L := by
  unfold allowance
  have h := Real.one_le_exp_iff.mpr (mul_nonneg (rate_pos hq).le hL)
  nlinarith

lemma cap_scale (hq : 1 ≤ q) (t L K : ℝ) :
    allowance q K L * exp (-(rate q)*t) = 2*K * exp (-((t-L)/q/5)) := by
  rw [allowance, mul_assoc, ← exp_add]
  congr 2
  have hq' : q ≠ 0 := by linarith
  unfold rate
  field_simp
  ring

theorem Refresh.cap (r : Refresh μ f q K L h) :
    ∃ g : Ω → ℝ, Integrable g μ ∧
      (∀ x, g x ≤ exp t / 2) ∧
      (∫ x, |f x - g x| ∂μ) ≤ allowance q K L * exp (-(rate q)*t) := by
  rw [cap_scale r.dimension]
  have hk := r.constant
  have hq : 0 < q := by linarith [r.dimension]
  let s := (t-L)/q
  rcases le_total s 0 with hs|hs
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => by positivity, ?_⟩
    have ha : (fun x => |f x - 0|) = f := funext fun x => by
      rw [sub_zero, abs_of_nonneg (r.positive x)]
    rw [ha]
    change _ ≤ 2*K * exp (-(s/5))
    have h1 : 1 ≤ exp (-(s/5)) := Real.one_le_exp_iff.mpr (by linarith)
    nlinarith [r.mass]
  have he : L+q*s = t := by
    unfold s
    rw [mul_div_cancel₀ _ hq.ne']
    ring
  rcases le_total s h with hb|hb
  · obtain ⟨g,hg,hi,hf⟩ := r.replace s hs hb
    rw [he] at hi
    refine ⟨g,hg,hi,hf.trans ?_⟩
    have ha : exp (-s) ≤ exp (-(s/5)) := exp_le_exp.mpr (by linarith)
    have hc : exp (-(h/5)) ≤ exp (-(s/5)) := exp_le_exp.mpr (by linarith)
    change _ ≤ 2*K * exp (-(s/5))
    nlinarith [mul_le_mul_of_nonneg_left ha hk, mul_le_mul_of_nonneg_left hc hk]
  · refine ⟨f, r.finite, fun x => (r.tallest x).trans ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hb hq.le])) (by norm_num)
    · simp only [sub_self, abs_zero, integral_zero]
      positivity

end Histogram
end

/-! ### CountRegion -/

noncomputable section

open scoped Classical BigOperators

namespace Histogram

/-! A finite first moment and polynomial growth of the reference
volume suffice at the other end of the logarithm. -/

open MeasureTheory Real Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f w : Ω → ℝ}
  {q K h L : ℝ}

def ball (w : Ω → ℝ) (s : ℝ) (x : Ω) : ℝ :=
  if w x ≤ exp s then 1 else 0

structure Location (μ : Measure Ω) (f w : Ω → ℝ) (q K : ℝ) : Prop where
  positive : ∀ x, 0 ≤ w x
  finite : Integrable (fun x => w x * f x) μ
  moment : (∫ x, w x * f x ∂μ) ≤ K
  volume : ∀ s : ℝ, 0 ≤ s → Integrable (ball w s) μ
  growth : ∀ s : ℝ, 0 ≤ s → (∫ x, ball w s x ∂μ) ≤ K * exp (q*s)

lemma scale_order (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    q * (rate q * t) ≤ t - rate q * t := by
  have h : rate q ≤ 1/5 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : q * rate q = 1/5 := by
    have h0 : q ≠ 0 := by linarith
    unfold rate
    field_simp
  rw [← mul_assoc, he]
  linarith [mul_le_mul_of_nonneg_right h ht]

theorem build (r : Refresh μ f q K L h) (z : Location μ f w q K) :
    Profile μ f (rate q) (allowance q K L) := by
  have ha := rate_pos r.dimension
  have hk := large_enough r.constant r.dimension r.shift
  refine ⟨ha,r.constant.trans hk,r.positive,r.measurable,r.finite,fun _ _ => r.cap,?_⟩
  intro t ht
  have hr := mul_nonneg ha.le ht
  let s := rate q * t
  refine ⟨ball w s,fun x => exp (-s) * (w x * f x),z.volume s hr,
    z.finite.const_mul _,fun x => ?_,?_,?_⟩
  · have hn := mul_nonneg (exp_pos (-s)).le (mul_nonneg (z.positive x) (r.positive x))
    unfold ball
    split
    · exact ⟨zero_le_one,hn,Or.inl le_rfl⟩
    · rename_i hh
      refine ⟨le_rfl,hn,Or.inr ?_⟩
      have hz := mul_le_mul_of_nonneg_right (not_le.mp hh).le (r.positive x)
      change f x ≤ exp (-s) * (w x * f x)
      rw [exp_neg, inv_mul_eq_div]
      exact (le_div_iff₀ (exp_pos _)).mpr ((mul_comm _ _).trans_le hz)
  · refine (z.growth s hr).trans ?_
    exact mul_le_mul hk (exp_le_exp.mpr (scale_order r.dimension ht)) (exp_pos _).le
      (r.constant.trans hk)
  · rw [integral_const_mul, mul_comm, neg_mul]
    exact mul_le_mul_of_nonneg_right (z.moment.trans hk) (exp_pos _).le

variable {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
  {ν : ∀ n, Measure (A n)} {F W : ∀ n, A n → ℝ} {H : ℕ → ℝ}

theorem histogram_limit (r : ∀ n, Refresh (ν n) (F n) q K L (H n))
    (z : ∀ n, Location (ν n) (F n) (W n) q K)
    (G : ℝ → ℝ) {s : ℝ}
    (hclip : ∀ t, 0 ≤ t → Tendsto (fun n => clipped (ν n) (F n) t) atTop (𝓝 (G t)))
    (hfinal : Tendsto G atTop (𝓝 s)) :
    Tendsto (fun n => entropy (ν n) (F n)) atTop (𝓝 s) :=
  entropy_limit (fun n => build (r n) (z n)) G hclip hfinal

end Histogram
end
