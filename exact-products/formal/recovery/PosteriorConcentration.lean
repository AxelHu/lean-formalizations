import PrefixTransport
import FiniteError
import SharedMotion

/-! ### BlockTilt -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {a : Ω → A} {b : Ω → B} {T S : Ω → Ω} {L : Motion Y A Z} {R : Motion Y B Z}

variable [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace A] [Nonempty A] {d : Y × (Z × Z) → ℝ≥0∞}

/-- The cost can be any [0,1]-valued test of the pair and visible
record. Its n-step value is calculated by a common transport. -/
theorem tilt_cost (D : Realizes L μ v a g T)
    (hd : Measurable d) (hl : ∀ u, d u ≤ 1)
    (hi : excess μ v a g ≠ ∞) (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (2 * log 2 - exp (-t)) * (dispersion μ v g d).toReal ≤
      n * (excess μ v a g).toReal + 20 * (4+t) * (dispersion μ v g (L.cost d n)).toReal := by
  let c := fun u ↦ 1 - d u
  have hc : Measurable c := measurable_const.sub hd
  have h₁ : ∀ u, c u ≤ 1 := fun _ ↦ tsub_le_self
  have h₂ : miss (S := Fin n → A) c = liftCost Prod.fst d := by
    funext u
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (hl (u.1.1,u.2))
  haveI := Measure.isProbabilityMeasure_map D.visible.aemeasurable (μ := μ)
  have h₃ : dispersion μ v g c + dispersion μ v g d = 1 :=
    compare_complement hc (fun u ↦ tsub_add_cancel_of_le (hl u))
  have h₄ := congrArg ENNReal.toReal h₃
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (dispersion_le D.visible h₁ μ g))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (dispersion_le D.visible hl μ g)),
    ENNReal.toReal_one] at h₄
  have h := prefix_tail (visible_record D) D.target L.move_meas D.carry hc h₁ n hi ht
  rwa [h₂,prefix_transport D n hd,show 1 - (dispersion μ v g c).toReal =
    (dispersion μ v g d).toReal by linarith only [h₄]] at h

end FlagRecovery.Polygon
end

/-! ### BlockMoment -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {a : Ω → A} {b : Ω → B} {T S : Ω → Ω} {L : Motion Y A Z} {R : Motion Y B Z}

variable [StandardBorelSpace Z] [Nonempty Z] {d f : Y × (Z × Z) → ℝ≥0∞}

lemma scale_cost (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (g : Ω → Z) (hf : Measurable f) (hu : ∀ u, f u ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ u, d u ≤ ENNReal.ofReal t * f u) :
    (dispersion μ v g d).toReal ≤ t * (dispersion μ v g f).toReal := by
  have hn := ne_top_of_le_ne_top ENNReal.one_ne_top (dispersion_le hv hu μ g)
  have he := dispersion_mono (μ := μ) (v := v) (g := g)
    (d := fun u ↦ ENNReal.ofReal t * f u) h
  rw [dispersion_scale μ v g hf] at he
  have hx := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at hx

lemma half_cost (D : Realizes L μ v a g T) (hf : Measurable f) (hu : ∀ u, f u ≤ 1)
    (hi : excess μ v a g ≠ ∞) (m : ℕ)
    (h : ∀ u, L.cost f m u ≤ ENNReal.ofReal (1/2) * f u) :
    (dispersion μ v g f).toReal ≤ 2 * m * (excess μ v a g).toReal := by
  have hx := scale_cost μ D.visible g hf hu (by norm_num : (0:ℝ) ≤ 1/2) h
  have hm := (D.finite_time hf m (L.potential_le hu m) (by finiteness)).1
  have hn := ne_top_of_le_ne_top ENNReal.one_ne_top (dispersion_le D.visible (L.cost_le hu m) μ g)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hn,ENNReal.mul_ne_top (by finiteness) hi⟩) hm
  rw [ENNReal.toReal_add hn (ENNReal.mul_ne_top (by finiteness) hi),mul_one,
    ENNReal.toReal_mul,ENNReal.toReal_natCast] at ht
  linarith only [hx,ht]

end FlagRecovery.Polygon
end

/-! ### BlockSlope -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {a : Ω → A} {b : Ω → B} {T S : Ω → Ω} {L : Motion Y A Z} {R : Motion Y B Z}

variable [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace A] [Nonempty A] {d : Y × (Z × Z) → ℝ≥0∞}

variable {f : Y × (Z × Z) → ℝ≥0∞}

/-- One contracting mean block for f, and a single n-step estimate
for the requested test. The remainder does not depend on the visible
record, information rate or n. -/
theorem block_slope (D : Realizes L μ v a g T) (hd : Measurable d) (hl : ∀ u, d u ≤ 1)
    (hf : Measurable f) (hu : ∀ u, f u ≤ 1) (hi : excess μ v a g ≠ ∞)
    (m : ℕ) (h : ∀ u, L.cost f m u ≤ ENNReal.ofReal (1/2) * f u)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (he : ∀ u, L.cost d n u ≤ ENNReal.ofReal (C * exp (-(c*n))) * f u) :
    (dispersion μ v g d).toReal ≤ (n / (2 * log 2) + remainder (C*(2*m)) c) *
      (excess μ v a g).toReal := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine slope_error h₁ hc (by positivity) ENNReal.toReal_nonneg ?_
    (tilt_cost D hd hl hi n h₁)
  apply (scale_cost μ D.visible g hf hu (by positivity) he).trans
  apply (mul_le_mul_of_nonneg_left (half_cost D hf hu hi m h) (by positivity)).trans
  exact le_of_eq (by ring)

end FlagRecovery.Polygon
end

/-! ### MotionDecay -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {X : Type*} [MeasurableSpace X]

def beyond (f : X → ℝ≥0∞) (x : ℝ) (u : X) :=
  if ENNReal.ofReal (exp (-x)) < f u then (1 : ℝ≥0∞) else 0

lemma beyond_measurable {f : X → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
    Measurable (beyond f x) :=
  Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

omit [MeasurableSpace X] in
lemma beyond_le (f : X → ℝ≥0∞) (x : ℝ) (u : X) : beyond f x u ≤ 1 := by
  unfold beyond
  split <;> simp

omit [MeasurableSpace X] in
lemma beyond_dom (f : X → ℝ≥0∞) (x : ℝ) (u : X) :
    beyond f x u ≤ ENNReal.ofReal (exp x) * f u := by
  unfold beyond
  split
  next h =>
    apply le_trans _ (mul_le_mul_right h.le _)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add,
      add_neg_cancel,Real.exp_zero, ENNReal.ofReal_one]
  exact bot_le

variable {d f : Y × (Z × Z) → ℝ≥0∞}

theorem scale_motion (L : Motion Y A Z) (hf : Measurable f)
    (r : ℝ≥0∞) (h : ∀ u, d u ≤ r * f u) (n : ℕ) :
    ∀ u, L.cost d n u ≤ r * L.cost f n u := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro u
    have hm : Measurable (fun b ↦ L.cost f n (L.carry (u.1,b) u.2)) := by
      apply (L.measurable_cost hf n).comp
      unfold Motion.carry
      fun_prop
    rw [Motion.cost,Motion.cost,Motion.step,Motion.step, ← lintegral_const_mul r hm]
    exact lintegral_mono fun _ ↦ ih _

end FlagRecovery.Polygon
end

/-! ### MotionTime -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {f : Y × (Z × Z) → ℝ≥0∞} {L : Motion Y A Z} {C γ β x : ℝ}

def geometric (L : Motion Y A Z) (f : Y × (Z × Z) → ℝ≥0∞) (C γ : ℝ) :=
  ∀ (n : ℕ) u, L.cost f n u ≤ ENNReal.ofReal (C * exp (-(γ*n))) * f u

def halfTime (C γ : ℝ) : ℕ := ⌈2*C/γ⌉₊

lemma half_time (hγ : 0 < γ) (h : geometric L f C γ) :
    ∀ u, L.cost f (halfTime C γ) u ≤ ENNReal.ofReal (1/2) * f u := by
  intro u
  apply (h _ _).trans
  gcongr
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  have h₁ : 2*C ≤ halfTime C γ * γ := (div_le_iff₀ hγ).mp (Nat.le_ceil _)
  linarith only [h₁,Real.add_one_le_exp (γ*(halfTime C γ : ℝ))]

lemma far_test (hf : Measurable f) (hC : 0 ≤ C) (hβ : 0 < β)
    (h : geometric L f C γ) (x : ℝ) :
    let n := ⌈x/β⌉₊
    ∀ u, L.cost (beyond f x) n u ≤ ENNReal.ofReal (C * exp (-((γ-β)*n))) * f u := by
  intro n u
  apply (scale_motion L hf _ (beyond_dom f x) n u).trans
  apply (mul_le_mul_right (h n u) (ENNReal.ofReal (exp x))).trans
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add]
  gcongr
  have h₁ : x ≤ n * β := (div_le_iff₀ hβ).mp (Nat.le_ceil _)
  linarith only [h₁]

end FlagRecovery.Polygon
end

/-! ### MotionTail -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {a : Ω → A} {b : Ω → B} {T S : Ω → Ω} {L : Motion Y A Z} {R : Motion Y B Z}

variable [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace A] [Nonempty A] {d : Y × (Z × Z) → ℝ≥0∞}

def constant (C γ β : ℝ) : ℝ :=
  1 + remainder (C*(2 * halfTime C γ)) (γ-β)

/-- A geometric bound on a common transport gives a linear posterior
moment and the first-segment coefficient for the logarithmic tail.
No independence from the shifted observation is required here. -/
theorem motion_tail (D : Realizes L μ v a g T) (hd : Measurable d) (hl : ∀ u, d u ≤ 1)
    (hi : excess μ v a g ≠ ∞)
    {C γ β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hg : β < γ)
    (h : geometric L d C γ) :
    (dispersion μ v g d).toReal ≤ 2 * halfTime C γ * (excess μ v a g).toReal ∧
    ∀ x : ℝ, 0 < x → (dispersion μ v g (beyond d x)).toReal ≤
      (x / β / (2 * log 2) + constant C γ β) * (excess μ v a g).toReal := by
  have hh := half_time (hβ.trans hg) h
  refine ⟨half_cost D hd hl hi _ hh,?_⟩
  intro x hx
  have hn : 0 < ⌈x/β⌉₊ := Nat.ceil_pos.mpr (div_pos hx hβ)
  apply (block_slope D (beyond_measurable hd x) (beyond_le _ _) hd hl hi _ hh hC
    (sub_pos.mpr hg) hn (far_test hd hC hβ h x)).trans
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  have h₁ := Nat.ceil_lt_add_one (div_pos hx hβ).le
  have h₂ := price_one.1
  have hp : 0 < 2 * log 2 := by linarith only [h₂]
  have h₃ : (⌈x/β⌉₊ : ℝ) / (2*log 2) - x / β / (2 * log 2) ≤ 1 := by
    rw [← sub_div, div_le_iff₀ hp]
    linarith only [h₁,h₂]
  unfold constant
  linarith only [h₃]

end FlagRecovery.Polygon
end

/-! ### MotionProduct -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost
open FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {F : Y × A → Y}

variable [MeasurableMul₂ G] {c : Z × Z → ℝ≥0∞}

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z} {B : Y × A → Y}

/-- A bound on actual independent chronological products yields
posterior concentration at every scale. The constants are independent
of the visible record. Take c to be a small power of a bounded metric. -/
theorem iid_tail (hL : Measurable L) (hF : Measurable F) (hB : Measurable B)
    (hv : Measurable v) (hg : Measurable g)
    (hf : ∀ᵐ w ∂iid p, v w = F (v (tailSeq 1 w),w 0))
    (hb : ∀ᵐ w ∂iid p, v (tailSeq 1 w) = B (v w,w 0))
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hc : Measurable c) (hl : ∀ z, c z ≤ 1)
    (hi : excess (iid p) v (fun w ↦ w 0) g ≠ ∞)
    {C γ β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hγ : β < γ)
    (h : ∀ (n : ℕ) z, meanCost p L c n z ≤ ENNReal.ofReal (C * exp (-(γ*n))) * c z) :
    let δ := (excess (iid p) v (fun w ↦ w 0) g).toReal
    (dispersion (iid p) v g (fun u ↦ c u.2)).toReal ≤ 2 * halfTime C γ * δ ∧
    ∀ x : ℝ, 0 < x →
      (dispersion (iid p) v g (fun u ↦ beyond c x u.2)).toReal ≤
        (x / β / (2 * log 2) + constant C γ β) * δ := by
  have R := intrinsic_source hL hF hv hg hf hB hb he
  have hm : Measurable (fun u : Y × (Z × Z) ↦ c u.2) := hc.comp measurable_snd
  exact motion_tail R hm (fun u ↦ hl u.2) hi hC hβ hγ
    (fun n u ↦ (meanCost_eq p hL hF hc n u).trans_le (h n u.2))

end FlagRecovery.Polygon
end
