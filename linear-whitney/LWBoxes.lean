import LWOneSided
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
Infinite convolution by interval averages, convergence of the derivative
towers and a quantitative plateau.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Box

namespace Box

def difference (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+d) - f x) / d

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y

lemma fundamental {f : ℝ → ℝ} (hc : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma derivative {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (d x : ℝ) :
    HasDerivAt (difference d f) (difference d g x) x :=
  (((h (x+d)).comp_add_const x d).sub (h x)).div_const d

lemma sampled {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∃ y ∈ Icc x (x+d), difference d f x = g y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right x hd)
    hc.continuousOn (fun t _ => h t)
  rw [add_sub_cancel_left] at he
  exact ⟨y,Ioo_subset_Icc_self hy,he.symm⟩

/-- The last available derivative at stage n is the n-fold finite difference.
All earlier rows of the next stage are box averages of existing rows. -/
def stage (d : ℕ → ℝ) (f : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, 0 => f
  | 0, _+1 => fun _ => 0
  | n+1, 0 => difference (d n) (primitive (stage d f n 0))
  | n+1, j+1 => difference (d n) (stage d f n j)

variable {d : ℕ → ℝ} {f : ℝ → ℝ} {n j : ℕ}

lemma cont (hc : Continuous f) (d : ℕ → ℝ) (n j : ℕ) :
    Continuous (stage d f n j) := by
  induction n generalizing j with
  | zero => cases j <;> simp [stage,hc,continuous_const]
  | succ n ih =>
    cases j with
    | zero =>
      rw [stage]
      exact continuous_iff_continuousAt.mpr fun x =>
        (derivative (fundamental (ih 0)) (d n) x).continuousAt
    | succ j =>
      rw [stage]
      exact (((ih j).comp (continuous_id.add continuous_const)).sub (ih j)).div_const _

lemma deriv (hc : Continuous f) (d : ℕ → ℝ) (hj : j < n) (x : ℝ) :
    HasDerivAt (stage d f n j) (stage d f n (j+1) x) x := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [stage,stage]
      exact derivative (fundamental (cont hc d n 0)) (d n) x
    | succ j =>
      rw [stage,stage]
      exact derivative (ih (Nat.lt_of_succ_lt_succ hj)) (d n) x

theorem sample (hc : Continuous f) (hd : ∀ k, 0 < d k) (hj : j ≤ n) (x : ℝ) :
    ∃ y ∈ Icc x (x+d n), stage d f (n+1) j x = stage d f n j y := by
  cases j with
  | zero =>
    rw [stage]
    exact sampled (fundamental (cont hc d n 0)) (hd n) x
  | succ j =>
    rw [stage]
    exact sampled (deriv hc d hj) (hd n) x

end Box

end Box

section Stage

namespace Box

variable {d : ℕ → ℝ} {f : ℝ → ℝ} {j n : ℕ}

def expense (d : ℕ → ℝ) (j : ℕ) := ∏ i ∈ range j, 2 / d i

lemma expense_pos (hd : ∀ i, 0 < d i) (j : ℕ) : 0 < expense d j :=
  prod_pos fun i _ => div_pos (by norm_num) (hd i)

lemma reaches (hc : Continuous f) (hd : ∀ i, 0 < d i) (n : ℕ) (x : ℝ) :
    ∃ y ∈ Icc x (x+∑ i ∈ range n, d i), stage d f n 0 x = f y := by
  induction n generalizing x with
  | zero => exact ⟨x,by simp,by simp [stage]⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := sample hc hd (Nat.zero_le n) x
    obtain ⟨y,hy,hh⟩ := ih t
    refine ⟨y,⟨ht.1.trans hy.1,?_⟩,he.trans hh⟩
    rw [sum_range_succ]
    linarith only [hy.2,ht.2]

theorem cost (hc : Continuous f) (hd : ∀ i, 0 < d i) (hm : ∀ x, |f x| ≤ 1)
    (hj : j ≤ n) (x : ℝ) : |stage d f n j x| ≤ expense d j := by
  induction n generalizing j x with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa [stage,expense] using hm x
  | succ n ih =>
    rcases lt_or_eq_of_le hj with hl|rfl
    · obtain ⟨y,_,he⟩ := sample hc hd (Nat.le_of_lt_succ hl) x
      rw [he]
      exact ih (Nat.le_of_lt_succ hl) y
    · rw [stage,difference,abs_div,abs_of_pos (hd n),expense,prod_range_succ]
      apply (div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add (ih le_rfl (x+d n)) (ih le_rfl x))) (hd n).le).trans_eq
      unfold expense
      ring

lemma variation {g q : ℝ → ℝ} {B x y a : ℝ} (hg : ∀ t, HasDerivAt g (q t) t)
    (hq : ∀ t, |q t| ≤ B) (hp : 0 ≤ B) (hy : y ∈ Icc x (x+a)) :
    |g y-g x| ≤ B*a := by
  rcases lt_or_eq_of_le hy.1 with hl|rfl
  · have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope g q hl hc.continuousOn (fun t _ => hg t)
    have ht' := hq t
    rw [ht,abs_div,abs_of_pos (sub_pos.mpr hl),div_le_iff₀ (sub_pos.mpr hl)] at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_left (by linarith only [hy.2]) hp)
  · rw [sub_self,abs_zero]
    exact mul_nonneg hp (by linarith only [hy.2])

theorem movement (hc : Continuous f) (hd : ∀ i, 0 < d i) (hm : ∀ x, |f x| ≤ 1)
    (hj : j < n) (x : ℝ) :
    |stage d f (n+1) j x - stage d f n j x| ≤ expense d (j+1)*d n := by
  obtain ⟨y,hy,he⟩ := sample hc hd hj.le x
  rw [he]
  exact variation (deriv hc d hj) (cost hc hd hm hj) (expense_pos hd _).le hy

end Box

end Stage

section Uniform

open scoped ContDiff

lemma rows_smooth {g : ℕ → ℝ → ℝ} (hg : ∀ j x, HasDerivAt (g j) (g (j+1) x) x) :
    ContDiff ℝ ∞ (g 0) ∧ ∀ j, iteratedDeriv j (g 0) = g j := by
  have he (j : ℕ) : iteratedDeriv j (g 0) = g j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun x => (hg j x).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (n := ⊤) ?_,he⟩
  intro j _ x
  rw [he]
  exact (hg j x).differentiableAt

namespace Box

def limit (d : ℕ → ℝ) (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  (∑' n, (stage d f (n+1) j x - stage d f n j x)) + stage d f 0 j x

variable {d : ℕ → ℝ} {f : ℝ → ℝ}

theorem uniform (hc : Continuous f) (hd : ∀ i, 0 < d i) (hm : ∀ x, |f x| ≤ 1)
    (hs : Summable d) (j : ℕ) :
    TendstoUniformly (fun n => stage d f n j) (limit d f j) atTop := by
  let δ := fun n x => stage d f (n+1) j x - stage d f n j x
  have hu : TendstoUniformly (fun m x => ∑ n ∈ range m, δ n x)
      (fun x => ∑' n, δ n x) atTop := by
    apply tendstoUniformlyOn_univ.mp
    apply tendstoUniformlyOn_tsum_nat_eventually (hs.mul_left (expense d (j+1)))
    filter_upwards [eventually_gt_atTop j] with n hn x _
    rw [Real.norm_eq_abs]
    exact movement hc hd hm hn x
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε he] with n hn x
  specialize hn x
  rw [Real.dist_eq, show ∑ i ∈ range n, δ i x =
      stage d f n j x - stage d f 0 j x from sum_range_sub (fun i => stage d f i j x) n] at hn
  rw [Real.dist_eq, limit,show ∀ a b c : ℝ, a+b-c = a-(c-b) from by intros;ring]
  exact hn

theorem smooth (hc : Continuous f) (hd : ∀ i, 0 < d i) (hm : ∀ x, |f x| ≤ 1)
    (hs : Summable d) :
    ContDiff ℝ ∞ (limit d f 0) ∧ ∀ j, iteratedDeriv j (limit d f 0) = limit d f j := by
  apply rows_smooth
  intro j
  apply hasDerivAt_of_tendstoUniformly (uniform hc hd hm hs (j+1)) _
    (uniform hc hd hm hs j).tendsto_at
  filter_upwards [eventually_gt_atTop j] with n hn
  exact deriv hc d hn

theorem final_cost (hc : Continuous f) (hd : ∀ i, 0 < d i) (hm : ∀ x, |f x| ≤ 1)
    (hs : Summable d) (j : ℕ) (x : ℝ) :
    |iteratedDeriv j (limit d f 0) x| ≤ expense d j := by
  rw [(smooth hc hd hm hs).2 j]
  apply le_of_tendsto ((uniform hc hd hm hs j).tendsto_at x).abs
  filter_upwards [eventually_ge_atTop j] with n hn
  exact cost hc hd hm hn x

theorem same (hc : Continuous f) (hd : ∀ i, 0 < d i) (hm : ∀ x, |f x| ≤ 1)
    (hs : Summable d) {x b : ℝ} (hf : ∀ y ∈ Icc x (x+∑' i, d i), f y = b) :
    limit d f 0 x = b := by
  apply tendsto_nhds_unique ((uniform hc hd hm hs 0).tendsto_at x)
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  obtain ⟨y,hy,he⟩ := reaches hc hd n x
  exact (he.trans (hf y ⟨hy.1,hy.2.trans (add_le_add_right
    (hs.sum_le_tsum _ fun i _ => (hd i).le) _)⟩)).symm

end Box

end Uniform

section Mask

open scoped ContDiff

/-- A mask with a plateau. The cost is attached to the original lengths,
before rescaling them to fit inside the collar. -/
structure Mask (r D : ℝ) (d : ℕ → ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  plateau : ∀ x, |x| ≤ r/4 → χ x = 1
  outside : ∀ x, r ≤ |x| → χ x = 0
  cost : ∀ j x, |iteratedDeriv j χ x| ≤ (16*D)^j * ∏ i ∈ range j, 1/d i

namespace Box

def tent (r x : ℝ) := min 1 (max 0 ((3*r-4*|x|)/r))

lemma tent_core {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r/2) : tent r x = 1 :=
  min_eq_left (le_max_of_le_right ((le_div_iff₀ hr).mpr (by linarith)))

lemma tent_zero {r x : ℝ} (hr : 0 < r) (hx : 3*r/4 ≤ |x|) : tent r x = 0 := by
  unfold tent
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le),min_eq_right zero_le_one]

theorem make {r D : ℝ} {d : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D)
    (hd : ∀ i, 0 < d i) (hs : Summable d) (ht : (∑' i, d i) ≤ D*r) :
    ∃ χ, Mask r D d χ := by
  let l := fun i => d i / (8*D)
  have hl (i) : 0 < l i := div_pos (hd i) (by positivity)
  have hls : Summable l := hs.div_const _
  have hlt : (∑' i, l i) ≤ r / 8 := by
    unfold l
    rw [tsum_div_const,div_le_iff₀ (by positivity)]
    linarith
  have hc : Continuous (tent r) := by unfold tent; fun_prop
  have hm (x : ℝ) : |tent r x| ≤ 1 := by
    unfold tent
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  refine ⟨limit l (tent r) 0,(smooth hc hl hm hls).1,?_,?_,?_⟩
  · intro x hx
    apply same hc hl hm hls
    intro y hy
    apply tent_core hr
    rw [abs_le] at hx ⊢
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hlt,hr]
  · intro x hx
    apply same hc hl hm hls
    intro y hy
    apply tent_zero hr
    rw [le_abs] at hx ⊢
    rcases hx with hx|hx
    · left; linarith only [hx,hy.1,hr]
    · right; linarith only [hx,hy.2,hlt,hr]
  · intro j x
    apply (final_cost hc hl hm hls j x).trans_eq
    have he (i : ℕ) (_ : i ∈ range j) : 2 / l i = 16*D * (1/d i) := by
      unfold l
      have hp := hd i
      field_simp
      ring
    rw [expense,prod_congr rfl he,prod_mul_distrib,prod_const,card_range]

end Box

end Mask

end MixedWhitney.Linear
