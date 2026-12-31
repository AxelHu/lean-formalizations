import Directions.Cubes

/-! # Additive savings from integrable inverse norms -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Gain

open Module
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Block d)]
    {g h : G} {α β s t : ℝ}

/-- The excess logarithmic norm u is paid at most d times. The data
need only exist at each letter. Their selection need not be measurable. -/
def Gain (d : ℕ) {G : Type*} [Group G] [MulAction G (Block d)]
    (g : G) (α s : ℝ) : Prop :=
  ∃ (A : Block d →ₗ[ℝ] Block d) (a : Block d) (u : ℝ),
    (∀ y : Block d, g⁻¹ • y = pull A a y) ∧ LinearMap.det A ≠ 0 ∧
    0 ≤ u ∧ (∀ y, ‖A y‖ ≤ exp (α+u) * ‖y‖) ∧
    s + d*u ≤ log |LinearMap.det A|

theorem Gain.one : Gain d (1:G) 0 0 := by
  refine ⟨LinearMap.id,0,0,?_,?_,le_rfl,?_,?_⟩
  · simp [pull]
  · simp
  · simp
  simp

theorem Gain.mul (hg : Gain d g α s) (hh : Gain d h β t) :
    Gain d (g*h) (α+β) (s+t) := by
  obtain ⟨A,a,u,hg,ha,hu,hA,hs⟩ := hg
  obtain ⟨B,b,v,hh,hb,hv,hB,ht⟩ := hh
  refine ⟨B.comp A,B a+b,u+v,?_,?_,add_nonneg hu hv,?_,?_⟩
  · intro y
    rw [mul_inv_rev,mul_smul,hg,hh]
    simp [pull,add_assoc]
  · rw [LinearMap.det_comp]
    exact mul_ne_zero hb ha
  · intro y
    rw [LinearMap.comp_apply,show α+β+(u+v) = β+v+(α+u) by ring,exp_add,mul_assoc]
    exact (hB _).trans (mul_le_mul_of_nonneg_left (hA y) (exp_pos _).le)
  rw [LinearMap.det_comp,abs_mul,log_mul (abs_ne_zero.mpr hb) (abs_ne_zero.mpr ha)]
  linarith only [hs,ht]

theorem Gain.word {A : Type*} (L : A → G) (e : A → ℝ)
    {n : ℕ} {w : Fin n → A} (h : ∀ i, Gain d (L (w i)) α (e (w i))) :
    Gain d (position L w) (n*α) (∑ i, e (w i)) := by
  induction n with
  | zero =>
    simp only [position,List.ofFn_zero,List.prod_nil,Nat.cast_zero,zero_mul,
      Finset.univ_eq_empty,Finset.sum_empty]
    exact Gain.one
  | succ n ih =>
    have hw := ih (w := fun i ↦ w i.succ) (fun i ↦ h i.succ)
    rw [position_step,Fin.sum_univ_succ,Nat.cast_succ,add_mul,one_mul,add_comm (_ * α)]
    exact (h 0).mul hw

end Gain

section Afford

open Module
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Block d)]
    {g h : G} {α β s t : ℝ}

theorem Gain.afford (h : Gain d g α s) {N : ℕ} (hn : 0 < N)
    (hs : α ≤ log N) {r : ℝ} (hr : 0 < r)
    (μ : Measure (Block d)) [IsProbabilityMeasure μ] (z : Address d) :
    codeSum μ (pair (index (r*N)) (index r))
      (fun _ ↦ d * (log 3 + log N) - s)
      {y : Block d | index (r*N) (g⁻¹ • y) = z} ≤ 1 := by
  obtain ⟨A,a,u,he,ha,hu,hA,ht⟩ := h
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  simp only [he]
  apply affine_code μ hr hn (exp_pos _) ha hA a z
  have hb : exp (α+u) ≤ (N:ℝ) * exp u := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le hN).mp hs) (exp_pos _).le
  have hc : (N:ℝ)+2*exp (α+u) ≤ 3 * N * exp u := by
    have hw := le_mul_of_one_le_right hN.le (one_le_exp_iff.mpr hu)
    linarith only [hw,hb]
  have hd := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) hN.ne',log_exp] at hd
  have hv := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg d)
  unfold price
  linarith only [ht,hv]

end Afford

section Truncate

open Module
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {d : ℕ} {G : Type*} [Group G] [MulAction G (Block d)]
    {g h : G} {α β s t : ℝ}

variable {A : Type*} [MeasurableSpace A] {p : Measure A}
    {J k : A → ℝ} {L : A → G}

def net (d : ℕ) (J k : A → ℝ) (m : ℕ) (x : A) :=
  J x - d * max 0 (k x - m)

lemma net_m (d : ℕ) (hJ : Measurable J) (hk : Measurable k) (m : ℕ) :
    Measurable (net d J k m) :=
  hJ.sub (measurable_const.mul (measurable_const.max (hk.sub_const _)))

omit [MeasurableSpace A] in
lemma net_bound (d : ℕ) (J k : A → ℝ) (m : ℕ) (x : A) :
    ‖net d J k m x‖ ≤ ‖J x‖ + d * ‖k x‖ := by
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_mul,Real.norm_natCast,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs]
  exact max_le (abs_nonneg _) ((sub_le_self _ (Nat.cast_nonneg _)).trans (le_abs_self _))

lemma net_price (d : ℕ) (hJ : Measurable J) (hk : Measurable k)
    (hJ' : Integrable J p) (hk' : Integrable k p) :
    Tendsto (fun m ↦ ∫ x, net d J k m x ∂p) atTop (𝓝 (∫ x, J x ∂p)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖J x‖ + d * ‖k x‖)
    (fun m ↦ (net_m d hJ hk m).aestronglyMeasurable)
    (hJ'.norm.add (hk'.norm.const_mul _)) (fun m ↦ ae_of_all _ (net_bound d J k m)) ?_
  filter_upwards with x
  apply Filter.EventuallyEq.tendsto
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (k x))] with m hm
  simp [net,max_eq_left (sub_nonpos.mpr hm)]

/-- J is the logarithmic Jacobian in the backward direction, k any
integrable upper bound on the logarithmic inverse norm. -/
def Backward (d : ℕ) {G : Type*} [Group G] [MulAction G (Block d)]
    (g : G) (J k : ℝ) : Prop :=
  ∃ (D : Block d →ₗ[ℝ] Block d) (a : Block d),
    (∀ y : Block d, g⁻¹ • y = pull D a y) ∧ LinearMap.det D ≠ 0 ∧
    (∀ y, ‖D y‖ ≤ exp k * ‖y‖) ∧ J ≤ log |LinearMap.det D|

theorem one_letter (hJ : Measurable J) (hk : Measurable k)
    (hJ' : Integrable J p) (hk' : Integrable k p)
    (h : ∀ᵐ a ∂p, Backward d (L a) (J a) (k a))
    (hs : s < ∫ a, J a ∂p) :
    ∃ (α : ℝ) (e : A → ℝ), 0 < α ∧ Measurable e ∧ Integrable e p ∧
      s < (∫ a, e a ∂p) ∧ ∀ᵐ a ∂p, Gain d (L a) α (e a) := by
  obtain ⟨m,hm,ht⟩ := ((eventually_gt_atTop 0).and
    ((net_price d hJ hk hJ' hk').eventually (Ioi_mem_nhds hs))).exists
  have hint : Integrable (fun x ↦ ‖J x‖ + d * ‖k x‖) p :=
    hJ'.norm.add (hk'.norm.const_mul _)
  refine ⟨m,net d J k m,Nat.cast_pos.mpr hm,net_m d hJ hk m,
    hint.mono' (net_m d hJ hk m).aestronglyMeasurable (ae_of_all _ (net_bound d J k m)),
    ht,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨D,x,he,hd,hD,hg⟩ := ha
  refine ⟨D,x,max 0 (k a - m),he,hd,le_max_left _ _,?_,?_⟩
  · intro y
    apply (hD y).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply exp_le_exp.mpr
    linarith only [le_max_right (0:ℝ) (k a - m)]
  rw [net,sub_add_cancel]
  exact hg

end Truncate

section Ratio

variable {d : ℕ} [NeZero d] {α γ θ : ℝ}

def slackRate (d : ℕ) (α γ : ℝ) := min (1/4) ((γ/α) / (4*d))

lemma slack_pos (d : ℕ) [NeZero d] (ha : 0 < α) (hg : 0 < γ) :
    0 < slackRate d α γ := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  unfold slackRate
  positivity

/-- A deterministic length proportional to the log refinement,
independent of the physical scale and of the sample. -/
theorem schedule (d : ℕ) [NeZero d] (ha : 0 < α) (hg : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧
      ∃ n : ℕ, n*α ≤ log N ∧
        d * (log 3 + log N) - n*γ ≤ d * (1-3*slackRate d α γ) * log N := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let θ := slackRate d α γ
  have ht : 0 < θ := slack_pos d ha hg
  have hθ : 4*d*θ ≤ γ/α := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ)<4*d)).mp (min_le_right _ _)
  have hlim : Tendsto (fun N : ℕ ↦ d*θ*log N) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hd ht)
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1,
    hlim.eventually (eventually_ge_atTop (d*log 3 + γ))] with N hN hL
  have h1 : 0 < log N := log_pos (by exact_mod_cast hN)
  let n := ⌊log N/α⌋₊
  refine ⟨hN,n,(le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg h1.le ha.le)),?_⟩
  have hf : log N/α < n+1 := Nat.lt_floor_add_one _
  have hx : log N * (4*d*θ) ≤ (n+1)*γ := by
    calc
      _ ≤ log N * (γ/α) := mul_le_mul_of_nonneg_left hθ h1.le
      _ = log N/α*γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hf.le hg.le
  change d * (log 3 + log N) - n*γ ≤ d * (1-3*θ) * log N
  linarith only [hx,hL]

def depth (d : ℕ) (θ : ℝ) (N : ℕ) := d*(1-2*θ)*log N

def width (θ : ℝ) (N : ℕ) := exp ((1-θ)*log N)

theorem widths (hθ : 0 < θ) (hu : θ ≤ 1/4) {N : ℕ} (hN : 1 < N) :
    0 < depth d θ N ∧ exp (depth d θ N) < (width θ N)^d ∧
    d*(1-3*θ)*log N ≤ (1-θ) * depth d θ N := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hn : 0 < log N := log_pos (by exact_mod_cast hN)
  unfold width depth
  refine ⟨mul_pos (mul_pos hd (by linarith)) hn,?_,?_⟩
  · rw [← exp_nat_mul,exp_lt_exp,mul_assoc]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith) hn) hd
  linarith only [mul_nonneg (mul_nonneg hd.le (sq_nonneg θ)) hn.le]

end Ratio

end LocalTest.Masked.Directions
end
