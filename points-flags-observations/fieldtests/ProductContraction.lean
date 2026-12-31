import SharedMotion
import ProductRates

/-! ### PairSource -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost
open FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {F : Y × A → Y}

def independent (p : Measure A) [IsProbabilityMeasure p]
    (hL : Measurable L) (hF : Measurable F) : Motion Y A Z where
  law := Kernel.const _ p
  markov := inferInstance
  push := F
  push_meas := hF
  move := fun u ↦ L u.1.2 • u.2
  move_meas := by fun_prop

lemma peel (p : Measure A) [IsProbabilityMeasure p] :
    (iid p).map (fun w ↦ (tailSeq 1 w,w 0)) = (iid p).prod p := by
  have hm := (measurable_tailSeq (A := A) 1).prodMk (measurable_pi_apply 0)
  have he : ((iid p).map fun w ↦ (tailSeq 1 w,w 0)) =
      (p.prod (iid p)).map Prod.swap := by
    conv_lhs => rw [← iid_prepend p, Measure.map_map hm measurable_prepend]
    rfl
  rw [he, Measure.prod_swap]

theorem intrinsic_source (hL : Measurable L) (hF : Measurable F)
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z} (hv : Measurable v) (hg : Measurable g)
    (hf : ∀ᵐ w ∂iid p, v w = F (v (tailSeq 1 w),w 0))
    {B : Y × A → Y} (hB : Measurable B)
    (hb : ∀ᵐ w ∂iid p, v (tailSeq 1 w) = B (v w,w 0))
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w)) :
    Realizes (independent p hL hF) (iid p) v (fun w ↦ w 0) g (tailSeq 1) := by
  refine ⟨hv, measurable_pi_apply _, hg, measurable_tailSeq 1, ?_, hf,
    he.mono fun _ hx ↦ hx.symm, B, hB, hb⟩
  have hκ : (Kernel.const Y p).comap v hv = Kernel.const _ p := by
    ext w s
    rfl
  change _ = iid p ⊗ₘ (Kernel.const Y p).comap v hv
  rw [hκ, Measure.compProd_const, peel]

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairMean -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost
open FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {F : Y × A → Y}

variable [MeasurableMul₂ G] {c : Z × Z → ℝ≥0∞}

/-- Simultaneous action in chronological product order, on the original
product probability space. -/
def meanCost (p : Measure A) [IsProbabilityMeasure p] (L : A → G)
    (c : Z × Z → ℝ≥0∞) (n : ℕ) (z : Z × Z) :=
  ∫⁻ w, c (position L (takeWord n w) • z.1, position L (takeWord n w) • z.2) ∂iid p

def advance (p : Measure A) (L : A → G) (c : Z × Z → ℝ≥0∞) (z : Z × Z) :=
  ∫⁻ a, c (L a • z.1,L a • z.2) ∂p

omit [MeasurableMul₂ G] in
lemma measurable_advance (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (hc : Measurable c) : Measurable (advance p L c) := by
  exact Measurable.lintegral_prod_right
    (f := fun (z : Z × Z) a ↦ c (L a • z.1,L a • z.2)) (by unfold Function.uncurry; fun_prop)

lemma meanCost_succ (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (hc : Measurable c) (n : ℕ) (z : Z × Z) :
    meanCost p L c (n+1) z = meanCost p L (advance p L c) n z := by
  let J := fun w ↦ position L (takeWord n w)
  have hJ : Measurable J := (measurable_position hL n).comp (measurable_takeWord n)
  let H := fun q : (ℕ → A) × A ↦
    c (L q.2 • J q.1 • z.1, L q.2 • J q.1 • z.2)
  have hH : Measurable H := by unfold H; fun_prop
  have he := lintegral_map (μ := iid p) hH
    ((measurable_tailSeq 1).prodMk (measurable_pi_apply 0))
  rw [peel, lintegral_prod _ hH.aemeasurable] at he
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro w
  rw [position_step, mul_smul, mul_smul]
  rfl

lemma step_cost (R : Motion Y A Z) (d : Y × (Z × Z) → ℝ≥0∞) (n : ℕ) :
    R.cost d (n+1) = R.cost (R.step d) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg R.step ih

theorem meanCost_eq (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (hF : Measurable F) (hc : Measurable c) (n : ℕ) (u : Y × (Z × Z)) :
    (independent p hL hF).cost (fun t ↦ c t.2) n u = meanCost p L c n u.2 := by
  induction n generalizing c with
  | zero => simp [Motion.cost, meanCost, position]
  | succ n ih =>
    rw [step_cost, meanCost_succ p hL hc]
    exact ih (measurable_advance p hL hc)

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairIid -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost
open FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {F : Y × A → Y}

variable [MeasurableMul₂ G] {c : Z × Z → ℝ≥0∞}

variable [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z} {B : Y × A → Y}

/-- A finite-block criterion for linear concentration of
the posterior around its diagonal. The law of the pair in the conclusion
uses independent samples over the same observed data. -/
theorem iid_block (hL : Measurable L) (hF : Measurable F) (hB : Measurable B)
    (hv : Measurable v) (hg : Measurable g)
    (hf : ∀ᵐ w ∂iid p, v w = F (v (tailSeq 1 w),w 0))
    (hb : ∀ᵐ w ∂iid p, v (tailSeq 1 w) = B (v w,w 0))
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hc : Measurable c) (hl : ∀ z, c z ≤ 1) (n : ℕ) {r : ℝ≥0∞} (hr : r < 1)
    (h : ∀ z, meanCost p L c n z ≤ r * c z) :
    dispersion (iid p) v g (fun u ↦ c u.2) ≤
      (n * excess (iid p) v (fun w ↦ w 0) g) / (1 - r) := by
  have R := intrinsic_source hL hF hv hg hf hB hb he
  have hm : Measurable (fun u : Y × (Z × Z) ↦ c u.2) := hc.comp measurable_snd
  have hx := R.block hm (fun u ↦ hl u.2) ENNReal.one_ne_top n hr
    (fun u ↦ (meanCost_eq p hL hF hc n u).trans_le (h u.2))
  simpa only [mul_one] using hx

end PairCost

end FlagRecovery.Decoder
end
