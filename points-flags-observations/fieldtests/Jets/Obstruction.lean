import Jets.Taylor

/-! # A deterministic test for an analytic zero set -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Jets
open LocalTest.Masked.Atlas

section Samples

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Submodule ℝ (X → ℝ)} {K : Set X}
    {f : (I → ℝ) → ℝ} {p : FormalMultilinearSeries ℝ (I → ℝ) ℝ} {y : I → ℝ}
    {q : ℕ → X → ℝ} {u : ℕ → X → I → ℝ} {t : ℕ → ℝ} {m e : ℕ}

/-- The pure algebraic input. Determination need only hold for
the functions on the chart, so algebraic relations cause no problem. -/
structure Testing (μ : Measure X) (P : Submodule ℝ (X → ℝ)) : Prop where
  finite : P.FG
  cont : ∀ f ∈ P, Continuous f
  detect : ∀ n : ℕ, Determines μ (P^n)

/-- A pullback expressed by homogeneous displacements about y.
No assertion at all is made about small chart denominators. -/
def Lands (f : (I → ℝ) → ℝ) (y : I → ℝ) (q : ℕ → X → ℝ)
    (u : ℕ → X → I → ℝ) (x : X) : Prop :=
  ∀ᶠ i : ℕ in atTop, ∃ v, u i x = q i x • v ∧ f (y+v) = 0

def scale (p : FormalMultilinearSeries ℝ (I → ℝ) ℝ) (m e : ℕ)
    (q : ℕ → X → ℝ) (u : ℕ → X → I → ℝ) (t : ℕ → ℝ) (i : ℕ) :=
  ((t i)^e)⁻¹ • cleared p m (q i) (u i)

omit [TopologicalSpace X] [MeasurableSpace X] in
theorem decay_on_zeros (hf : HasFPowerSeriesAt f p y) (ht : ∀ i, 0 < t i)
    {x : X} (hc : Lands f y q u x)
    (hb : Tendsto (fun i ↦ ‖u i x‖^m / (t i)^e) atTop (𝓝 0)) :
    Tendsto (fun i ↦ scale p m e q u t i x) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := zeros_bound hf m
  have hl := hb.const_mul C
  rw [mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hl
  filter_upwards [hc] with i hi
  obtain ⟨v,hu,hv⟩ := hi
  have hh := ht i
  dsimp only [scale,Pi.smul_apply,smul_eq_mul]
  rw [cleared_eq hu,hu,norm_mul,norm_inv,norm_pow,Real.norm_of_nonneg hh.le,
    norm_mul,norm_pow,norm_smul,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hC _ hv) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem uniform_on_zeros (h : Testing μ P) (hf : HasFPowerSeriesAt f p y)
    (ht : ∀ i, 0 < t i) (hq : ∀ i, q i ∈ P)
    (hu : ∀ i j, (fun x ↦ u i x j) ∈ P)
    (hc : ∀ᵐ x ∂μ, Lands f y q u x)
    (hb : ∀ᵐ x ∂μ, Tendsto (fun i ↦ ‖u i x‖^m / (t i)^e) atTop (𝓝 0))
    (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, |scale p m e q u t i x| < ε := by
  refine compact_transfer (h.detect m) (h.finite.pow m) (power_continuous h.cont m)
    hk (fun i ↦ Submodule.smul_mem _ _ (cleared_mem p m (hq i) (hu i))) ?_ he
  filter_upwards [hc,hb] with x hx hx'
  exact decay_on_zeros hf ht hx hx'

end Samples

section Probe

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Submodule ℝ (X → ℝ)} {K : Set X}
    {f : (I → ℝ) → ℝ} {p : FormalMultilinearSeries ℝ (I → ℝ) ℝ} {y : I → ℝ}
    {q : ℕ → X → ℝ} {u : ℕ → X → I → ℝ} {t : ℕ → ℝ} {m e : ℕ}

/-- One test displacement in a compact set for each sufficiently
late index. The input points need not be points of the support. -/
def Reaches (q : ℕ → X → ℝ) (u : ℕ → X → I → ℝ) (t : ℕ → ℝ) (v : I → ℝ) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ i : ℕ in atTop, ∃ x ∈ K, δ ≤ |q i x| ∧ u i x = q i x • t i • v

theorem sample_ray (h : Testing μ P) (hf : HasFPowerSeriesAt f p y)
    (ht : ∀ i, 0 < t i) (hq : ∀ i, q i ∈ P)
    (hu : ∀ i j, (fun x ↦ u i x j) ∈ P)
    (hc : ∀ᵐ x ∂μ, Lands f y q u x)
    (hb : ∀ᵐ x ∂μ, Tendsto (fun i ↦ ‖u i x‖^m / (t i)^e) atTop (𝓝 0))
    {v : I → ℝ} (hr : Reaches q u t v) :
    Tendsto (fun i ↦ p.partialSum m (t i • v) / (t i)^e) atTop (𝓝 0) := by
  obtain ⟨K,hk,δ,hd,hr⟩ := hr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hT := uniform_on_zeros h hf ht hq hu hc hb hk
    (mul_pos (pow_pos hd m) he)
  filter_upwards [hT,hr] with i hi hi'
  obtain ⟨x,hx,hδ,hv⟩ := hi'
  have hh := hi x hx
  dsimp only [scale,Pi.smul_apply,smul_eq_mul] at hh
  rw [cleared_eq hv,abs_mul,abs_inv,abs_mul,abs_pow (q i x)] at hh
  rw [Real.dist_eq,sub_zero,abs_div]
  apply (mul_lt_mul_iff_right₀ (pow_pos hd m)).mp
  calc
    _ ≤ |q i x|^m * (|p.partialSum m (t i • v)| / |t i ^ e|) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hδ _) (by positivity)
    _ = |t i ^ e|⁻¹ * (|q i x|^m * |p.partialSum m (t i • v)|) := by ring
    _ < _ := hh

end Probe

section Obstruction

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Submodule ℝ (X → ℝ)} {K : Set X}
    {f : (I → ℝ) → ℝ} {p : FormalMultilinearSeries ℝ (I → ℝ) ℝ} {y : I → ℝ}
    {q : ℕ → X → ℝ} {u : ℕ → X → I → ℝ} {t : ℕ → ℝ} {m e : ℕ}

def Resolves (μ : Measure X) (u : ℕ → X → I → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ e : ℕ, ∃ m : ℕ, e < m ∧
    ∀ᵐ x ∂μ, Tendsto (fun i ↦ ‖u i x‖^m / (t i)^e) atTop (𝓝 0)

/-- A deterministic obstruction to a positive zero fibre. The
inputs need only determine bounded-degree functions qualitatively.
The rational charts, anchors and speeds may all move. -/
theorem obstruction (h : Testing μ P) (ht : ∀ i, 0 < t i)
    (ht' : Tendsto t atTop (𝓝 0))
    (hq : ∀ i, q i ∈ P) (hu : ∀ i j, (fun x ↦ u i x j) ∈ P)
    (hb : Resolves μ u t) (hr : ∀ v, Reaches q u t v)
    {U : Set (I → ℝ)} (hU : IsOpen U) (hC : IsPreconnected U) (hy : y ∈ U)
    (hf : AnalyticOnNhd ℝ f U) (hn : ∃ z ∈ U, f z ≠ 0)
    (hc : ∀ᵐ x ∂μ, Lands f y q u x) : False := by
  obtain ⟨v,hv,hv'⟩ := has_ray hU hC hy hf hn
  obtain ⟨e,c,hc',hg⟩ := germ_order hv hv'
  obtain ⟨m,he,hb'⟩ := hb e
  obtain ⟨p,hp⟩ := hf y hy
  have hs := sample_ray h hp ht hq hu hc hb' (hr v)
  have hh := (remainder_ray hp ht ht' he v).add hs
  simp only [← add_div,sub_add_cancel,add_zero] at hh
  exact hc' (tendsto_nhds_unique (hg t ht ht') hh)

end Obstruction

end LocalTest.Masked.Jets
end
