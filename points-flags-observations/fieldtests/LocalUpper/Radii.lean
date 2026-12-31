import LocalUpper.Return

/-! # Filling all radii from a dense collection of times -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalUpper
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood Mesh

section Radii

variable {Ω Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y]
    {μ : Measure Ω} {b : Ω → Y} {x : Ω} {a D t u q : ℝ}

def UpperAt (μ : Measure Ω) (b : Ω → Y) (u : ℝ) (x : Ω) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (r ^ u) ≤ μ {y | dist (b y) (b x) < r}

def Upper (μ : Measure Ω) (b : Ω → Y) (D : ℝ) (x : Ω) :=
  ∀ u : ℝ, D < u → UpperAt μ b u x

def ExactAt (μ : Measure Ω) (b : Ω → Y) (D : ℝ) (x : Ω) :=
  Mesh.Lower μ b D x ∧ Upper μ b D x

lemma all_radii (hq : 0 < q) (hu : 0 < u) (ha : a < u*q)
    (h : ∀ᶠ (n : ℕ) in atTop, mass (-a*n) ≤ μ {y | dist (b y) (b x) < depth q n}) :
    UpperAt μ b u x := by
  have hc := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (hc.eventually (eventually_ge_atTop (u*q))))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (depth_pos q N))] with r hr hr'
  change 0 < r at hr
  change r < exp (-q*N) at hr'
  have hl := Real.log_lt_log hr hr'
  rw [Real.log_exp] at hl
  let n := ⌈-log r / q⌉₊
  have h₁ : (N : ℝ) < -log r / q := (lt_div_iff₀ hq).mpr (by linarith)
  obtain ⟨hm,hp⟩ := hN n (Nat.lt_ceil.mpr h₁).le
  have h₂ : -log r ≤ (n : ℝ)*q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have h₃ : ((n : ℝ)-1)*q < -log r := (lt_div_iff₀ hq).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one ((Nat.cast_nonneg N).trans h₁.le)))
  have hd : depth q n ≤ r := by
    rw [depth,← Real.log_le_log_iff (exp_pos _) hr,Real.log_exp]
    linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hm.trans
    (measure_mono fun _ hy ↦ lt_of_lt_of_le hy hd))
  rw [Real.rpow_def_of_pos hr,Real.exp_le_exp]
  linarith only [hp,mul_lt_mul_of_pos_left h₃ hu]

theorem upper_at (ht : 0 < t) (ha : 0 ≤ a) (hu : a < u*t)
    (h : Frequent (fun n ↦ mass (-a*n) ≤ μ {y | dist (b y) (b x) < depth t n})) :
    UpperAt μ b u x := by
  have hp : 0 < u := pos_of_mul_pos_left (ha.trans_lt hu) ht.le
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_iff₀' hp).mpr hu)
  have hq₀ := (div_nonneg ha hp.le).trans_lt hq
  have hδ := (div_lt_one ht).mpr hq'
  obtain ⟨M,hM,_,hh⟩ := h (1-q/t) (sub_pos.mpr hδ) (sub_lt_self _ (div_pos hq₀ ht))
  apply all_radii hq₀ hp ((div_lt_iff₀' hp).mp hq)
  filter_upwards [hh] with n hn
  have hv := hn.1
  rw [sub_sub_cancel,div_mul_eq_mul_div] at hv
  have hd : depth t (M n) ≤ depth q n := by
    rw [depth,depth,exp_le_exp]
    linarith only [(div_le_iff₀ ht).mp hv]
  have hc := mul_le_mul_of_nonpos_left (Nat.cast_le (α := ℝ) |>.mpr (hM n)) (neg_nonpos.mpr ha)
  exact (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hc)).trans
    (hn.2.trans (measure_mono (fun _ hy ↦ lt_of_lt_of_le hy hd)))

end Radii

end LocalUpper
end
