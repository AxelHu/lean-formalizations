import Forecasts.Transfer
import Forecasts.Capital

/-! # Discounting a whole interval by its log likelihood -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Discount

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}

/- Even when later used as a weight in a test, the cumulative likelihood
up to time n is determined by the refined history at time n. -/
omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [StandardBorelSpace Z] in
theorem represent (E : Record μ (pair v z) T a) (n : ℕ) :
    ∃ W : History (Y × Z) A n → ℝ≥0∞, Measurable W ∧ ∀ᵐ x ∂μ,
      W (past (pair v z) a T n x) = mass (-Orbit.score T (reading μ v z a) n x) := by
  let G : Scores (Y × Z) A := fun j r ↦ step μ v z a (current E j r.1,r.2)
  have hm : Measurable (step μ v z a) := measurable_llr ..
  have hg (j : ℕ) : Measurable (G j) :=
    hm.comp (((current_m E j).comp measurable_fst).prodMk measurable_snd)
  let W : History (Y × Z) A n → ℝ≥0∞ := fun h ↦
    mass (-account G 0 n (shorten (Nat.zero_add n).le h))
  have hw : Measurable W :=
    ((account_m hg 0 n).comp (shorten_m _)).neg.exp.ennreal_ofReal
  refine ⟨W,hw,?_⟩
  filter_upwards [ae_all_iff.mpr (state E)] with x hx
  change mass (-account G 0 n (past (pair v z) a T (0+n) x)) = _
  rw [sampled,Orbit.score]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  unfold G
  rw [hx,Nat.zero_add]
  rfl

end Discount

section Restore

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}

def increment (T : Ω → Ω) (f : Ω → ℝ) (i k : ℕ) (x : Ω) :=
  Orbit.score T f k x - Orbit.score T f i x

omit [MeasurableSpace Ω] [Nonempty Ω] in
lemma inc_step (T : Ω → Ω) (f : Ω → ℝ) (i k : ℕ) (x : Ω) :
    increment T f i (k+1) x = increment T f i k x + f (T^[k] x) := by
  simp only [increment,Orbit.score,Finset.sum_range_succ]
  ring

/-- The old history may already contain a long prefix. The initial weight
may use that prefix in addition to the refined record. -/
theorem restore (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞)
    {U : History (Y × Z) A i → ℝ≥0∞} (hu : Measurable U)
    {B : History Y A i → ℝ≥0∞} (hb : Measurable B)
    (h : ∀ g : History Y A i → ℝ≥0∞, Measurable g →
        (∫⁻ x, U (past (pair v z) a T i x) * g (past v a T i x) ∂μ) ≤
        ∫⁻ x, B (past v a T i x) * g (past v a T i x) ∂μ)
    (hik : i ≤ k) {H : History Y A k → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, (U (past (pair v z) a T i x) * mass (-increment T (reading μ v z a) i k x)) *
      H (past v a T k x) ∂μ) ≤
    ∫⁻ x, B (past v a T i x) * H (past v a T k x) ∂μ := by
  induction k, hik using Nat.le_induction with
  | base =>
    simpa only [increment,sub_self,neg_zero,mass,exp_zero,ENNReal.ofReal_one,mul_one]
      using h H hH
  | succ n hin ih =>
    obtain ⟨W,hW,hw⟩ := represent E n
    obtain ⟨V,hV,hv⟩ := represent E i
    let t (r : History (Y × Z) A n) :=
      U (shorten hin r) * (W r / V (shorten hin r))
    have ht : Measurable t := (hu.comp (shorten_m hin)).mul (hW.div (hV.comp (shorten_m hin)))
    have e : ∀ᵐ x ∂μ, t (past (pair v z) a T n x) =
        U (past (pair v z) a T i x) * mass (-increment T (reading μ v z a) i n x) := by
      filter_upwards [hw,hv] with x h₁ h₂
      change _ * (W (past (pair v z) a T n x) / V (past (pair v z) a T i x)) = _
      rw [h₁,h₂,ratio,increment,neg_sub_neg,neg_sub]
      rfl
    have h₁ := change_one D E hi hH ht
    have h₂ := base_step D hH (hb.comp (shorten_m hin))
    refine le_trans ?_ (le_trans h₁ (le_trans ?_ ((ih (roll_m D hH)).trans h₂.ge)))
    · apply le_of_eq
      apply lintegral_congr_ae
      filter_upwards [e] with x hx
      rw [inc_step,neg_add,← mass_mul,hx]
      simp only [mul_assoc]
    · apply le_of_eq
      apply lintegral_congr_ae
      filter_upwards [e] with x hx
      rw [hx]

end Restore

end Forecasts
end
