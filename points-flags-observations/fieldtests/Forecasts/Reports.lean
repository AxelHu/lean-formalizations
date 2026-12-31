import Forecasts.Intervals

/-! # Upper bounds for reports read after any initial prefix -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Price

variable {Ω A Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {Q : Ω → U} {i k : ℕ}

/- Test the sampled value with a function of the observed history. -/
omit [Countable U] in
lemma initial (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hq : Measurable Q) (u : U) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, {q | Q q = u}.indicator (fun _ ↦ (1:ℝ≥0∞)) x * g (v x) ∂μ) =
    ∫⁻ x, cell (post μ v x) Q u * g (v x) ∂μ := by
  let f (b : Y × Ω) := {x | Q x = u}.indicator (fun _ ↦ (1:ℝ≥0∞)) b.2 * g b.1
  have hm : Measurable f :=
    ((measurable_const.indicator (level hq u)).comp measurable_snd).mul (hg.comp measurable_fst)
  have he := Measure.lintegral_compProd (μ := μ.map v) (κ := condDistrib id v μ) hm
  rw [compProd_map_condDistrib measurable_id.aemeasurable,
    lintegral_map hm (hv.prodMk measurable_id),lintegral_map
      (hm.lintegral_kernel_prod_right' (κ := condDistrib id v μ)) hv] at he
  refine he.trans (lintegral_congr fun x ↦ ?_)
  dsimp only [f]
  rw [lintegral_mul_const _ (measurable_const.indicator (level hq u)),lintegral_indicator
    (level hq u),setLIntegral_const,one_mul]
  rfl

def price (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (Q : Ω → U) (i : ℕ) (u : U) (r : History Y A i) :=
  cell (Readings.source μ (past v a T i) r) Q u

omit [Countable U] in
lemma price_m (μ : Measure Ω) [IsProbabilityMeasure μ] (hq : Measurable Q) (i : ℕ) (u : U) :
    Measurable (price μ v a T Q i u) :=
  (Readings.source μ (past v a T i)).measurable_coe (level hq u)

end Price

section Cover

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}
variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    {Q : Ω → U} {q : History (Y × Z) A i → U}

omit [Countable U] in
theorem readable (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) (hQ : Measurable Q) (hq : Measurable q)
    (he : ∀ᵐ x ∂μ, q (past (pair v z) a T i x) = Q x) (u : U) (hik : i ≤ k)
    {H : History Y A k → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, ({y | Q y = u}.indicator (fun _ ↦ (1:ℝ≥0∞)) x *
       mass (-increment T (reading μ v z a) i k x)) *
       (H (past v a T k x) / price μ v a T Q i u (past v a T i x)) ∂μ) ≤
    ∫⁻ x, H (past v a T k x) ∂μ := by
  let V := {r | q r = u}.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hV : Measurable V := measurable_const.indicator (level hq u)
  have hv : ∀ᵐ x ∂μ, V (past (pair v z) a T i x) =
      {y | Q y = u}.indicator (fun _ ↦ (1:ℝ≥0∞)) x := by
    filter_upwards [he] with x hx
    simp only [V,Set.indicator,mem_setOf_eq,hx]
  let B := price μ v a T Q i u
  have hb : Measurable B := price_m μ hQ i u
  have h (g : History Y A i → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, V (past (pair v z) a T i x) * g (past v a T i x) ∂μ) ≤
      ∫⁻ x, B (past v a T i x) * g (past v a T i x) ∂μ := by
    refine le_of_eq (Eq.trans (lintegral_congr_ae ?_) (initial μ (past_m D i) hQ u hg))
    filter_upwards [hv] with x hx
    rw [hx]
  let F (r : History Y A k) := H r / B (shorten hik r)
  have hf : Measurable F := hH.div (hb.comp (shorten_m hik))
  refine le_trans ?_ (le_trans (restore D E hi hV hb h hik hf) ?_)
  · refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [hv] with x hx
    rw [hx]
    rfl
  exact lintegral_mono (fun _ ↦ ENNReal.mul_div_le)

end Cover

section Upper

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}
variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    {Q : Ω → U} {q : History (Y × Z) A i → U}

theorem upper (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) (hQ : Measurable Q) (hq : Measurable q)
    (he : ∀ᵐ x ∂μ, q (past (pair v z) a T i x) = Q x) (m : ℕ) (t : ℝ) :
    μ {x | ¬ profit μ v a T Q i m x ≤ increment T (reading μ v z a) i (i+m) x + t} ≤ mass (-t) := by
  let n := i+m
  let H (u : U) (r : History Y A n) := cell (Readings.source μ (past v a T n) r) Q u
  have hh (u) : Measurable (H u) :=
    (Readings.source μ (past v a T n)).measurable_coe (level hQ u)
  let G := increment T (reading μ v z a) i n
  have hm : Measurable G := by
    have hf := (characteristics D.observable E.observable.snd D.letter hi).1
    have hm' (k) : Measurable (Orbit.score T (reading μ v z a) k) :=
      Finset.measurable_fun_sum _ fun j _ ↦ hf.comp (D.shift.iterate j)
    exact (hm' n).sub (hm' i)
  let V (u : U) (x : Ω) := ({y | Q y = u}.indicator (fun _ ↦ (1:ℝ≥0∞)) x *
       mass (-G x)) * (H u (past v a T n x) / price μ v a T Q i u (past v a T i x))
  have hv (u) : Measurable (V u) :=
    ((measurable_const.indicator (level hQ u)).mul hm.neg.exp.ennreal_ofReal).mul
      (((hh u).comp (past_m D _)).div ((price_m μ hQ i u).comp (past_m D i)))
  have h₁ (u) : μ {x | mass t ≤ V u x} ≤ mass (-t) * ∫⁻ x, H u (past v a T n x) ∂μ :=
    (threshold (hv u) t).trans (mul_le_mul_right (readable D E hi hQ hq he u (show i ≤ n from Nat.le_add_right _ _) (hh u)) _)
  refine le_trans ?_ ((measure_iUnion_le (μ := μ) (fun u ↦ {x | mass t ≤ V u x})).trans
    ((ENNReal.tsum_le_tsum h₁).trans_eq ?_))
  · refine measure_mono_ae ?_
    filter_upwards [post_positive μ (past_m D i) hQ,
      post_positive μ (past_m D n) hQ] with x hx hy
    intro h
    refine mem_iUnion.mpr ⟨Q x,?_⟩
    change mass t ≤ V (Q x) x
    have h₀ : x ∈ {y | Q y = Q x} := rfl
    unfold V
    rw [Set.indicator_of_mem h₀,one_mul]
    exact ratio_gain hx hy h
  · rw [ENNReal.tsum_mul_left,← lintegral_tsum (f := fun u x ↦ H u (past v a T n x))
        (fun u ↦ ((hh u).comp (past_m D _)).aemeasurable)]
    have ht (x) : ∑' u, H u (past v a T n x) = 1 :=
      (cellwise (belief μ v (tape T a) n x) hQ).trans measure_univ
    simp_rw [ht]
    simp

end Upper

end Forecasts
end
