import Nested.Decoder

/-! # Capacity from a stationary estimate on one inverse fibre -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Increments
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood

section Growth

variable {Ω A Y V : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V}
    {M : (Y × A) × V → V} {r : Ω → ℝ} {x : Ω} {q b e : ℝ}
variable [MetricSpace V]

def Stretch (M : (Y × A) × V → V) (T : Ω → Ω) (v : Ω → Y) (a : Ω → A)
    (Z : Ω → V) (r : Ω → ℝ) (x : Ω) :=
  ∀ z, dist (Z (T x)) (M ((v x,a x),z)) ≤ exp (r x) * dist (Z x) z

omit [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y] in
lemma iterate (h : ∀ n : ℕ, Stretch M T v a Z r (T^[n] x)) (z : V) (n : ℕ) :
    dist (Z (T^[n] x)) (Wagers.proposal v a T M x z n) ≤
      exp (score T r n x) * dist (Z x) z := by
  induction n generalizing x z with
  | zero => simp [Wagers.proposal,score]
  | succ n ih =>
    have h₀ : Stretch M T v a Z r x := h 0
    have h' (t : ℕ) : Stretch M T v a Z r (T^[t] (T x)) := by
      rw [← Function.iterate_succ_apply]
      exact h _
    rw [Function.iterate_succ_apply,Wagers.successor,score_succ,exp_add]
    apply (ih h' _).trans
    calc
      _ ≤ exp (score T r n (T x)) * (exp (r x) * dist (Z x) z) :=
        mul_le_mul_of_nonneg_left (h₀ _) (exp_pos _).le
      _ = _ := by ring

lemma linear_cost (ht : Ergodic T μ) (hr : Measurable r) (hi : Integrable r μ)
    (hc : (∫ x, r x ∂μ) < b) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ t : ℕ, score T r t x ≤ C+b*t := by
  have he : (∫ x, r x-b ∂μ) < 0 := by
    rw [integral_sub hi (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_neg.mpr hc
  filter_upwards [Likelihood.bounded ht (hr.sub measurable_const)
    (hi.sub (integrable_const _)) he] with x hx
  obtain ⟨C,hC⟩ := hx
  refine ⟨C,fun t ↦ ?_⟩
  have h := hC t
  simp only [score,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  unfold score
  linarith only [h]

end Growth

section Control

variable {Ω A Y V : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V}
    {M : (Y × A) × V → V} {r : Ω → ℝ} {x : Ω} {q b e : ℝ}
variable [MetricSpace V]

omit [MeasurableSpace A] [MeasurableSpace Y] in
theorem follows (ht : Ergodic T μ) (hr : Measurable r) (hi : Integrable r μ)
    (h : ∀ᵐ x ∂μ, Stretch M T v a Z r x)
    (hc : (∫ x, r x ∂μ) < b) (hb : 0 ≤ b) (hq : 0 ≤ q) (hd : b*q < 1) :
    Wagers.Tracks μ T v a M Z id Z q := by
  intro ε hε
  have hall : ∀ᵐ x ∂μ, ∀ j : ℕ, Stretch M T v a Z r (T^[j] x) :=
    ae_all_iff.mpr fun j ↦ (ht.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae h
  have hs := Nested.attenuate (W := fun _ ↦ 1) ht measurable_const
    (fun _ ↦ zero_le_one) hq hε
  filter_upwards [hall,linear_cost ht hr hi hc,hs] with x hx h₁ h₂
  obtain ⟨C,hC⟩ := h₁
  filter_upwards [h₂ _ (Nested.decays C 1 hd)] with n hn
  intro z hz
  refine le_trans (Finset.sum_le_sum ?_) hn
  intro j hj
  have hv := (Nat.cast_le.mpr (Finset.mem_range.mp hj).le).trans (Wagers.size_bound hq _)
  apply min_le_min le_rfl
  rw [mul_one]
  refine (iterate hx z j).trans ?_
  refine le_trans ?_ (Nested.budget zero_le_one hb (hC j) hv)
  rw [one_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [dist_comm]
  exact hz.le

end Control

section Capacity

variable {Ω A Y V : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V}
    {M : (Y × A) × V → V} {r : Ω → ℝ} {x : Ω} {q b e : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [BorelSpace V]

theorem capacity (D : Record μ v T a) (ht : Ergodic T μ)
    (hm : Measurable M) (hz : Measurable Z)
    (hr : Measurable r) (hi : Integrable r μ) (hc : (∫ x, r x ∂μ) ≤ e)
    (h : ∀ᵐ x ∂μ, Stretch M T v a Z r x) :
    Wagers.channel μ v Z a (posterior μ v a) ≤
      ENNReal.ofReal ((Module.finrank ℝ V:ℝ) * max 0 e) := by
  apply Wagers.ceiling (Z := Z) D ht hm hz measurable_id
  intro q hq hq'
  have he : max 0 e < 1/q := max_lt (by positivity) ((lt_div_iff₀ hq).mpr hq')
  obtain ⟨b,hb,hb'⟩ := exists_between he
  exact follows ht hr hi h (hc.trans_lt (lt_of_le_of_lt (le_max_right _ _) hb))
    ((le_max_left _ _).trans hb.le) hq.le ((lt_div_iff₀ hq).mp hb')

end Capacity

end Increments
end
