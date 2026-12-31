import Wagers.Budget
import Wagers.Intervals

/-! # Mean tracking and the revenue on a single interval -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Compare

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}
variable [MetricSpace V]
    {B : Type*} [MetricSpace B] [MeasurableSpace B] {U : Ω → B} {proj : V → B}
    {l r b L c : ℝ} {f : (Y × B) × A → ℝ}

def miss (T : Ω → Ω) (v : Ω → Y) (a : Ω → A) (M : (Y × A) × V → V)
    (proj : V → B) (U : Ω → B) (x : Ω) (z : V) (t : ℕ) :=
  min 1 (dist (U (T^[t] x)) (proj (proposal v a T M x z t)))

/-- The inverse proposal need only agree with the true coordinate
on average, uniformly over the ball of initial proposals. -/
def Tracks (μ : Measure Ω) (T : Ω → Ω) (v : Ω → Y) (a : Ω → A) (M : (Y × A) × V → V)
    (Z : Ω → V) (proj : V → B) (U : Ω → B) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ z, dist z (Z x) < Mesh.depth 1 n →
    ∑ t ∈ Finset.range (size r n), miss T v a M proj U x z t ≤ ε*n

def charge (g : (Y × V) × A → ℝ) (T : Ω → Ω) (v : Ω → Y) (a : Ω → A)
    (M : (Y × A) × V → V) (x : Ω) (z : V) (t : ℕ) :=
  g ((v (T^[t] x),proposal v a T M x z t),a (T^[t] x))

def projectScore (proj : V → B) (f : (Y × B) × A → ℝ) (y : (Y × V) × A) :=
  f ((y.1.1,proj y.1.2),y.2)

def read (f : (Y × B) × A → ℝ) (v : Ω → Y) (a : Ω → A) (U : Ω → B) (x : Ω) :=
  f ((v x,U x),a x)

lemma score_error (h : Regular f b L) (y u u' a) :
    f ((y,u),a) - f ((y,u'),a) ≤ (2*b+L+1) * min 1 (dist u u') := by
  have hb := h.cost
  have hL := h.rate
  rcases le_total 1 (dist u u') with hd | hd
  · rw [min_eq_left hd,mul_one]
    linarith only [(abs_le.mp (h.bound ((y,u),a))).2,(abs_le.mp (h.bound ((y,u'),a))).1,hL]
  rw [min_eq_right hd]
  exact (h.compare _ _ _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) dist_nonneg)

omit [MeasurableSpace Ω] [MeasurableSpace V] [MetricSpace V] in
lemma comparison (h : Regular f b L) (x : Ω) (z : V) (n : ℕ) :
    (∑ t ∈ window l r n, read f v a U (T^[t] x)) -
      (∑ t ∈ window l r n, charge (projectScore proj f) T v a M x z t) ≤
    (2*b+L+1) * ∑ t ∈ Finset.range (size r n), miss T v a M proj U x z t := by
  have hb := h.cost
  have hL := h.rate
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (subset l le_rfl n)
      (fun _ _ _ ↦ le_min zero_le_one dist_nonneg)) (by positivity : 0 ≤ 2*b+L+1))
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ score_error h _ _ _ _

end Compare

section Segment

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}
variable [MetricSpace V]
    {B : Type*} [MetricSpace B] [MeasurableSpace B] {U : Ω → B} {proj : V → B}
    {l r b L c : ℝ} {f : (Y × B) × A → ℝ}

variable [StandardBorelSpace A] [Nonempty A]

def Segment (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (v : Ω → Y) (a : Ω → A)
    (M : (Y × A) × V → V) (Z : Ω → V) (l r c : ℝ) : Prop :=
  ∃ g : (Y × V) × A → ℝ, Measurable g ∧ Fair (posterior μ v a) g ∧
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ z, dist z (Z x) < Mesh.depth 1 n →
      (r-l) * c * n ≤ ∑ t ∈ window l r n, charge g T v a M x z t

theorem segment [StandardBorelSpace Y] [BorelSpace B] [SecondCountableTopology B]
    (hv : Measurable v) (ha : Measurable a) (ht : Ergodic T μ)
    (hU : Measurable U) (hp : Measurable proj)
    (h : Tracks μ T v a M Z proj U r) (hl : 0 ≤ l) (hr : l < r)
    (hc : Below c (channel μ v U a (posterior μ v a))) :
    Segment μ T v a M Z l r c := by
  obtain ⟨f,b,L,hf,hb,hc'⟩ := earn hv hU ha hc
  have hm : Measurable (projectScore proj f) :=
    hf.measurable.comp ((measurable_fst.fst.prodMk (hp.comp measurable_fst.snd)).prodMk
      measurable_snd)
  refine ⟨projectScore proj f,hm,fun y z ↦ hb y (proj z),?_⟩
  have hv' : Measurable (read f v a U) := hf.measurable.comp ((hv.prodMk hU).prodMk ha)
  have hi : Integrable (read f v a U) μ := int hv' (fun _ ↦ hf.bound _)
  let q := ∫ x, read f v a U x ∂μ
  change c < q at hc'
  obtain ⟨t,ht₀,ht₁⟩ := exists_between (mul_lt_mul_of_pos_left hc' (sub_pos.mpr hr))
  let C := 2*b+L+1
  have hC : 0 < C := by
    have h₁ := hf.cost
    have h₂ := hf.rate
    unfold C
    positivity
  have hε := div_pos (sub_pos.mpr ht₀) hC
  filter_upwards [Likelihood.limit ht hv' hi,h _ hε] with x hx h'
  have hc₀ := (on_window hl hr.le hx).eventually (lt_mem_nhds ht₁)
  filter_upwards [h',hc₀,eventually_gt_atTop 0] with n hn h₀ hn'
  intro z hz
  have hu := (lt_div_iff₀ (by exact_mod_cast hn' : (0:ℝ) < n)).mp h₀
  have hw := (comparison (proj := proj) (M := M) (U := U) (T := T) (v := v) (a := a)
    (l := l) (r := r) hf x z n).trans (mul_le_mul_of_nonneg_left (hn z hz) hC.le)
  have hmul : C * ((t - (r-l)*c)/C*n) = (t-(r-l)*c)*n := by field_simp
  dsimp only [C] at hmul
  rw [hmul] at hw
  linarith only [hw,hu]

end Segment

end Wagers
end
