import Triangles.Recovery

/-! # Bounded Lipschitz approximation with a prescribed uniform bound -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Infimum

variable {E : Type*} [MetricSpace E] {f : E → ℝ} {b : ℝ}

def floorAt (f : E → ℝ) (n : ℕ) (x : E) : ℝ := ⨅ y, f y + n * dist x y

lemma below (hf : ∀ x, |f x| ≤ b) (n : ℕ) (x : E) :
    BddBelow (range (fun y ↦ f y + n * dist x y)) := by
  refine ⟨-b,?_⟩
  rintro _ ⟨y,rfl⟩
  exact ((abs_le.mp (hf y)).1).trans (le_add_of_nonneg_right (by positivity))

lemma bound (hf : ∀ x, |f x| ≤ b) (n : ℕ) (x : E) : floorAt f n x ≤ f x := by
  exact ciInf_le_of_le (below hf n x) x (by rw [dist_self,mul_zero,add_zero])

lemma bounded (hf : ∀ x, |f x| ≤ b) (n : ℕ) (x : E) : |floorAt f n x| ≤ b := by
  haveI : Nonempty E := ⟨x⟩
  refine abs_le.mpr ⟨le_ciInf fun y ↦ ?_,(bound hf n x).trans (abs_le.mp (hf x)).2⟩
  exact ((abs_le.mp (hf y)).1).trans (le_add_of_nonneg_right (by positivity))

lemma shift (hf : ∀ x, |f x| ≤ b) (n : ℕ) (x y : E) :
    floorAt f n x - floorAt f n y ≤ n * dist x y := by
  haveI : Nonempty E := ⟨x⟩
  rw [sub_le_comm]
  apply le_ciInf
  intro z
  exact sub_le_iff_le_add.mpr ((ciInf_le (below hf n x) z).trans (by
    have h := mul_le_mul_of_nonneg_left (dist_triangle x y z) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h]))

lemma lipschitz (hf : ∀ x, |f x| ≤ b) (n : ℕ) :
    LipschitzWith n (floorAt f n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_natCast,abs_sub_le_iff]
  exact ⟨shift hf n x y,by rw [dist_comm]; exact shift hf n y x⟩

lemma converges (hf : ∀ x, |f x| ≤ b) (hc : Continuous f) (x : E) :
    Tendsto (fun n ↦ floorAt f n x) atTop (𝓝 (f x)) := by
  haveI : Nonempty E := ⟨x⟩
  apply tendsto_order.mpr
  refine ⟨?_,fun z hz ↦ Eventually.of_forall fun n ↦ (bound hf n x).trans_lt hz⟩
  intro z hz
  obtain ⟨t,ht,ht'⟩ := exists_between hz
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) _ (sub_pos.mpr ht')
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((t+b)/δ))] with n hn
  refine lt_of_lt_of_le ht (le_ciInf fun y ↦ ?_)
  by_cases hy : dist x y < δ
  · rw [dist_comm] at hy
    have h₀ := h hy
    rw [Real.dist_eq,abs_lt] at h₀
    exact le_add_of_le_of_nonneg (by linarith only [h₀.1]) (by positivity)
  have hd := (div_le_iff₀ hδ).mp hn
  have h₁ := mul_le_mul_of_nonneg_left (not_lt.mp hy) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hd,h₁,(abs_le.mp (hf y)).1]

end Infimum

section Smooth

variable {E : Type*} [MetricSpace E] {f : E → ℝ} {b : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {ε : ℝ}

def clip (b x : ℝ) := max (-b) (min b x)

lemma clip_near {x : ℝ} (hx : |x| ≤ b) (y : ℝ) : ‖x - clip b y‖ ≤ ‖x - y‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_le_iff]
  unfold clip
  constructor
  · rw [sub_le_iff_le_add',← sub_le_iff_le_add]
    apply le_max_of_le_right
    exact le_min (sub_le_self _ (abs_nonneg _) |>.trans (abs_le.mp hx).2)
      (sub_le_comm.mp (le_abs_self _))
  rw [sub_le_iff_le_add]
  exact max_le ((abs_le.mp hx).1.trans (le_add_of_nonneg_left (abs_nonneg _)))
    ((min_le_right b y).trans (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (le_refl _)).2))

lemma clip_bound (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hb) (min_le_left _ _)⟩

lemma regularize (hf : ∀ x, |f x| ≤ b) (hc : Continuous f) :
    Tendsto (fun n ↦ ∫ x, ‖f x - floorAt f n x‖ ∂μ) atTop (𝓝 0) := by
  have h0 : (∫ _ : E, (0:ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ b+b)
    (fun n ↦ (hc.sub (lipschitz hf n).continuous).norm.aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hf x) (bounded hf n x))
  simpa using (tendsto_const_nhds (x := f x) |>.sub (converges hf hc x)).norm

theorem approximation [μ.WeaklyRegular] (hm : Measurable f) (hb : 0 ≤ b)
    (hf : ∀ x, |f x| ≤ b) (hε : 0 < ε) :
    ∃ g : E → ℝ, (∀ x, |g x| ≤ b) ∧ (∃ n : ℕ, LipschitzWith n g) ∧
      (∫ x, ‖f x - g x‖ ∂μ) ≤ ε := by
  have hi : Integrable f μ :=
    (integrable_const b).mono' hm.aestronglyMeasurable (ae_of_all _ hf)
  obtain ⟨g,hg,hgi⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  let h := fun x ↦ clip b (g x)
  have hc : Continuous h := continuous_const.max (continuous_const.min g.continuous)
  have hh : ∀ x, |h x| ≤ b := fun _ ↦ clip_bound hb _
  obtain ⟨n,hn⟩ := ((regularize (μ := μ) hh hc).eventually (gt_mem_nhds (half_pos hε))).exists
  have hl := lipschitz hh n
  refine ⟨_,bounded hh n,⟨n,hl⟩,?_⟩
  have h₀ : Integrable h μ :=
    (integrable_const b).mono' hc.aestronglyMeasurable (ae_of_all _ hh)
  have h₁ : Integrable (floorAt h n) μ :=
    (integrable_const b).mono' hl.continuous.aestronglyMeasurable (ae_of_all _ (bounded hh n))
  refine le_trans (integral_mono (hi.sub h₁).norm
    ((hi.sub hgi).norm.add (h₀.sub h₁).norm) (fun x ↦ ?_)) ?_
  · exact (norm_sub_le_norm_sub_add_norm_sub (f x) (h x) (floorAt h n x)).trans
      (add_le_add_left (clip_near (hf x) (g x)) _)
  simp only [Pi.add_apply]
  rw [integral_add (hi.sub hgi).norm (h₀.sub h₁).norm]
  exact (add_le_add hg hn.le).trans (add_halves _).le

end Smooth

end Wagers
end
