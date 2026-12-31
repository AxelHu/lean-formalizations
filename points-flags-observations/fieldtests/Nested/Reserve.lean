import Nested.Orbit

/-! # An inverse error estimate uniform over earlier times -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Nested
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past

section Reserve

open Matrix
variable {Ω A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {d k j : ℕ}
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {L : Form d (Y × A)}
    {X : Ω → Frame d} {Z : Ω → Block d} {e : Block d} {x : Ω} {q ε : ℝ}
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {b : ℝ}

lemma logs_m (hv : Measurable v) (ha : Measurable a) (L : Form d (Y × A)) (i : Fin d) :
    Measurable (logs L v a i) :=
  (continuous_abs.measurable.comp ((L.lengths i).comp (hv.prodMk ha))).log

lemma loss (ht : Ergodic T μ) (hv : Measurable v) (ha : Measurable a)
    (i : Fin d) (hi : Integrable (logs L v a i) μ)
    (hc : -b < ∫ x, logs L v a i x ∂μ) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ t, -Likelihood.score T (logs L v a i) t x ≤ C+b*t := by
  have he : (∫ x, -logs L v a i x - b ∂μ) < 0 := by
    have hneg : Integrable (fun x ↦ -logs L v a i x) μ := hi.neg
    rw [integral_sub hneg (integrable_const b),integral_neg,integral_const,probReal_univ,one_smul]
    linarith only [hc]
  filter_upwards [Likelihood.bounded ht ((logs_m hv ha L i).neg.sub measurable_const)
    (hi.neg.sub (integrable_const _)) he] with x hx
  obtain ⟨C,hC⟩ := hx
  refine ⟨C,fun t ↦ ?_⟩
  have h := hC t
  simp only [Likelihood.score,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  unfold Likelihood.score
  linarith only [h]

theorem reserve (ht : Ergodic T μ) (hv : Measurable v) (ha : Measurable a)
    (hi : ∀ i, Integrable (logs L v a i) μ) (hj : j ≤ d)
    (hc : ∀ i : Fin d, i.val < j → -b < ∫ x, logs L v a i x ∂μ) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ (i : Fin d), i.val < j → ∀ t,
      -Likelihood.score T (logs L v a i) t x ≤ C+b*t := by
  have h := fun i : Fin j ↦ loss ht hv ha (Fin.castLE hj i) (hi _) (hc _ i.isLt)
  filter_upwards [ae_all_iff.mpr h] with x hx
  choose B hB using hx
  refine ⟨∑ i, |B i|,fun i h₁ t ↦ ?_⟩
  let k : Fin j := ⟨i.val,h₁⟩
  have h₂ : B k ≤ ∑ i, |B i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k))
  exact (hB k t).trans (add_le_add h₂ le_rfl)

end Reserve

section Allowance

open Matrix
variable {Ω A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {d k j : ℕ}
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {L : Form d (Y × A)}
    {X : Ω → Frame d} {Z : Ω → Block d} {e : Block d} {x : Ω} {q ε : ℝ}
variable {b C : ℝ} {Z₀ : Block d} {n : ℕ}

def allowance (C b q u : ℝ) (n : ℕ) := exp (C+(b*q-1)*n) * u

lemma decays (C u : ℝ) (h : b*q < 1) :
    Tendsto (allowance C b q u) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr h)
  have he := (tendsto_exp_atBot.comp ht).const_mul (exp C) |>.mul_const u
  change Tendsto (fun n ↦ allowance C b q u n) _ _
  simpa only [Function.comp_def,allowance,exp_add,mul_zero,zero_mul] using he

lemma budget {u r : ℝ} {t : ℕ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hr : r ≤ C+b*t) (ht : (t:ℝ) ≤ q*n) :
    exp r * (u * Mesh.depth 1 n) ≤ allowance C b q u n := by
  rw [Mesh.depth,allowance,← mul_assoc,mul_comm _ u,mul_assoc,← exp_add,mul_comm u]
  apply mul_le_mul_of_nonneg_right _ hu
  exact exp_le_exp.mpr (by linarith only [hr,mul_le_mul_of_nonneg_left ht hb])

theorem internal (h : ∀ t : ℕ, Step L v a T X Z (T^[t] x))
    (h₀ : ∀ i : Fin d, i.val < j → Z₀ i = Z x i) {z : Block d}
    (hz : dist z Z₀ < Mesh.depth 1 n)
    (hb : 0 ≤ b) (hl : ∀ i : Fin d, i.val < j → ∀ t,
      -Likelihood.score T (logs L v a i) t x ≤ C+b*t)
    {t : ℕ} (ht : (t:ℝ) ≤ q*n) (i : Fin d) (hi : i.val < j) :
    |err (X (T^[t] x)) (Z (T^[t] x)) (attempt L v a T x z t) i| ≤
      allowance C b q (weight (X x).inv) n := by
  rw [iterate_error h]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    (budget (weight_nn _) hb (hl _ hi _) ht)
  have hu : CutRecovery.Lower (X x) := (h 0).first
  refine row_bound hu.right i ?_
  intro r hr
  have hd := (dist_pi_le_iff (Mesh.depth_pos _ _).le).mp hz.le r
  rw [Real.dist_eq,h₀ r (lt_of_le_of_lt hr hi)] at hd
  exact hd

end Allowance

end Nested
end
