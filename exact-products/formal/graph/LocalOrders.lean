import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! ### GraphScales -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-!
The order of local mass functions allows a fixed change of radius.
No pointwise doubling assumption is required.
-/

abbrev small := 𝓝[>] (0 : ℝ)

lemma positive : ∀ᶠ r in small, 0 < r := self_mem_nhdsWithin

lemma scale {a : ℝ} (ha : 0 < a) : Tendsto (fun r : ℝ ↦ a*r) small small := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, positive.mono fun _ hr ↦ mul_pos ha hr⟩
  have h : Tendsto (fun r : ℝ ↦ a*r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul a
  exact h.mono_left nhdsWithin_le_nhds

def Controls (f g : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r in small, f r ≤ a * g (b*r)

structure EquivalentMass (f g : ℝ → ℝ) : Prop where
  direct : Controls f g
  reverse : Controls g f

def Below (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in small, f r ≤ C * r ^ s

def Above (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in small, r ^ s ≤ C * f r

variable {f g h : ℝ → ℝ} {s : ℝ}

lemma Controls.trans (p : Controls f g) (q : Controls g h) : Controls f h := by
  obtain ⟨a,b,ha,hb,u⟩ := p
  obtain ⟨c,d,hc,hd,v⟩ := q
  refine ⟨a*c,d*b,mul_pos ha hc,mul_pos hd hb,?_⟩
  filter_upwards [u, (scale hb).eventually v] with r hu hv
  rw [mul_assoc, mul_assoc d]
  exact hu.trans (mul_le_mul_of_nonneg_left hv ha.le)

lemma EquivalentMass.symm (p : EquivalentMass f g) : EquivalentMass g f :=
  ⟨p.reverse,p.direct⟩

lemma EquivalentMass.trans (p : EquivalentMass f g) (q : EquivalentMass g h) :
    EquivalentMass f h :=
  ⟨p.direct.trans q.direct, q.reverse.trans p.reverse⟩

lemma Controls.below (p : Controls f g) (hs : Below g s) : Below f s := by
  obtain ⟨a,b,ha,hb,u⟩ := p
  obtain ⟨c,hc,v⟩ := hs
  refine ⟨a*c*b^s, by positivity, ?_⟩
  filter_upwards [positive, u, (scale hb).eventually v] with r hr hu hv
  refine hu.trans ((mul_le_mul_of_nonneg_left hv ha.le).trans_eq ?_)
  dsimp
  rw [Real.mul_rpow hb.le hr.le]
  ring

lemma Controls.above (p : Controls f g) (hs : Above f s) : Above g s := by
  obtain ⟨a,b,ha,hb,u⟩ := p
  obtain ⟨c,hc,v⟩ := hs
  have sc := scale (inv_pos.mpr hb)
  refine ⟨b^s*c*a, by positivity, ?_⟩
  filter_upwards [positive,sc.eventually u,sc.eventually v] with r hr hu hv
  have e : b * (b⁻¹ * r) = r := mul_inv_cancel_left₀ hb.ne' r
  calc
    r^s = b^s * (b⁻¹ * r)^s := by
      rw [← Real.mul_rpow hb.le (by positivity : 0 ≤ b⁻¹ * r),e]
    _ ≤ b^s * (c * (a * g (b * (b⁻¹ * r)))) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hu hc.le)) (by positivity)
    _ = _ := by rw [e]; ring

lemma EquivalentMass.below (p : EquivalentMass f g) : Below f s ↔ Below g s :=
  ⟨p.reverse.below, p.direct.below⟩

lemma EquivalentMass.above (p : EquivalentMass f g) : Above f s ↔ Above g s :=
  ⟨p.direct.above, p.reverse.above⟩

end DimensionLift
end

/-! ### GraphCuts -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-! Lower and upper local dimensions, specified by their power tests. -/

def LowerAtLeast (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ s < d, Below f s

def UpperAtMost (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ s > d, Above f s

def Exact (f : ℝ → ℝ) (d : ℝ) : Prop :=
  LowerAtLeast f d ∧ UpperAtMost f d

variable {f g : ℝ → ℝ} {d a s : ℝ}

lemma Below.mul (u : Below f d) (v : Below g s)
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r) :
    Below (f*g) (d+s) := by
  obtain ⟨A,hA,h⟩ := u
  obtain ⟨B,hB,k⟩ := v
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [positive,h,k] with r hr u v
  rw [Pi.mul_apply, Real.rpow_add hr, mul_mul_mul_comm]
  exact mul_le_mul u v (hg r) ((hf r).trans u)

lemma Above.mul (u : Above f d) (v : Above g s) :
    Above (f*g) (d+s) := by
  obtain ⟨A,hA,h⟩ := u
  obtain ⟨B,hB,k⟩ := v
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [positive,h,k] with r hr u v
  rw [Pi.mul_apply, Real.rpow_add hr, mul_mul_mul_comm]
  exact mul_le_mul u v (by positivity) (le_trans (by positivity) u)

lemma Below.cancel (u : Below (f*g) (d+s)) (v : Above f d)
    (hg : ∀ r, 0 ≤ g r) : Below g s := by
  obtain ⟨A,hA,h⟩ := u
  obtain ⟨B,hB,k⟩ := v
  refine ⟨B*A,mul_pos hB hA,?_⟩
  filter_upwards [positive,h,k] with r hr u v
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr d)
  calc
    r ^ d * g r ≤ B * f r * g r := mul_le_mul_of_nonneg_right v (hg r)
    _ = B * (f*g) r := mul_assoc _ _ _
    _ ≤ B * (A * r ^ (d+s)) := mul_le_mul_of_nonneg_left u hB.le
    _ = _ := by rw [Real.rpow_add hr]; ring

lemma Above.cancel (u : Above (f*g) (d+s)) (v : Below f d)
    (hg : ∀ r, 0 ≤ g r) : Above g s := by
  obtain ⟨A,hA,h⟩ := u
  obtain ⟨B,hB,k⟩ := v
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [positive,h,k] with r hr u v
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr d)
  calc
    r ^ d * r ^ s = r ^ (d+s) := (Real.rpow_add hr _ _).symm
    _ ≤ A * (f*g) r := u
    _ ≤ A * ((B * r ^ d) * g r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (hg r)) hA.le
    _ = _ := by ring

/-- Equality of the lower and upper dimensions as two independent cuts. -/
def Adds (joint fibre : ℝ → ℝ) (d : ℝ) : Prop :=
  (∀ t, LowerAtLeast joint (d+t) ↔ LowerAtLeast fibre t) ∧
  (∀ t, UpperAtMost joint (d+t) ↔ UpperAtMost fibre t)

theorem Adds.exact (p : Adds f g d) (q : Exact g s) : Exact f (d+s) :=
  ⟨(p.1 _).mpr q.1, (p.2 _).mpr q.2⟩

theorem addition {h : ℝ → ℝ} (p : EquivalentMass h (f*g)) (hd : Exact f d)
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r) : Adds h g d := by
  constructor
  · intro t
    constructor
    · intro u s hs
      let b := d + (t-s)/2
      exact ((p.below.mp (u (b+s) (by dsimp [b]; linarith))).cancel
        (hd.2 b (by dsimp [b]; linarith)) hg)
    · intro u s hs
      let b := d - (d+t-s)/2
      rw [show s = b + (s-b) by ring]
      exact p.below.mpr ((hd.1 b (by dsimp [b]; linarith)).mul
        (u (s-b) (by dsimp [b]; linarith)) hf hg)
  · intro t
    constructor
    · intro u s hs
      let b := d - (s-t)/2
      exact ((p.above.mp (u (b+s) (by dsimp [b]; linarith))).cancel
        (hd.1 b (by dsimp [b]; linarith)) hg)
    · intro u s hs
      let b := d + (s-d-t)/2
      rw [show s = b + (s-b) by ring]
      exact p.above.mpr ((hd.2 b (by dsimp [b]; linarith)).mul
        (u (s-b) (by dsimp [b]; linarith)))

end DimensionLift
end

/-! ### GraphLogarithms -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-!
Identify both cuts with strict eventual bounds for the usual ratio
of logarithms. These definitions include infinite upper exponents
without taking a supremum in the conditionally complete real order.
-/

def ratio (f : ℝ → ℝ) (r : ℝ) := Real.log (f r) / Real.log r

lemma absorb {s b : ℝ} (h : s < b) (C : ℝ) :
    ∀ᶠ r in small, C * r ^ b < r ^ s := by
  have h' : 0 < b-s := sub_pos.mpr h
  have hc : Tendsto (fun r : ℝ ↦ C * r^(b-s)) small (𝓝 0) := by
    have u := (Real.continuousAt_rpow_const 0 (b-s) (Or.inr h'.le)).tendsto
    simpa [Real.zero_rpow h'.ne'] using (u.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [positive, hc.eventually (gt_mem_nhds zero_lt_one)] with r hr h1
  change C * r^(b-s) < 1 at h1
  rw [Real.rpow_sub hr, ← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos hr s),one_mul] at h1
  exact h1

variable {f : ℝ → ℝ} {d : ℝ}

lemma power_test (hf : ∀ᶠ r in small, 0 < f r) (s : ℝ) :
    ∀ᶠ r in small, (s < ratio f r ↔ f r < r^s) ∧ (ratio f r < s ↔ r^s < f r) := by
  filter_upwards [positive,hf,Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot 0)] with r hr hx hl
  have hp := Real.rpow_pos_of_pos hr s
  rw [ratio,lt_div_iff_of_neg hl, div_lt_iff_of_neg hl,← Real.log_rpow hr,
    Real.log_lt_log_iff hx hp,Real.log_lt_log_iff hp hx]
  exact ⟨Iff.rfl,Iff.rfl⟩

lemma lower_iff (hf : ∀ᶠ r in small, 0 < f r) :
    LowerAtLeast f d ↔ ∀ s < d, ∀ᶠ r in small, s < ratio f r := by
  constructor
  · intro p s hs
    obtain ⟨b,hb,hb'⟩ := exists_between hs
    obtain ⟨C,_,u⟩ := p b hb'
    filter_upwards [u,absorb hb C,power_test hf s] with r hu hC t
    exact t.1.mpr (hu.trans_lt hC)
  · intro p s hs
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [p s hs,power_test hf s] with r hp t
    rw [one_mul]
    exact (t.1.mp hp).le

lemma upper_iff (hf : ∀ᶠ r in small, 0 < f r) :
    UpperAtMost f d ↔ ∀ s > d, ∀ᶠ r in small, ratio f r < s := by
  constructor
  · intro p s hs
    obtain ⟨b,hb,hb'⟩ := exists_between hs
    obtain ⟨C,hC,u⟩ := p b hb
    filter_upwards [u,absorb hb' C,power_test hf s] with r hu hv t
    exact t.2.mpr (lt_of_mul_lt_mul_left (hv.trans_le hu) hC.le)
  · intro p s hs
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [p s hs,power_test hf s] with r hp t
    rw [one_mul]
    exact (t.2.mp hp).le

theorem exact_iff (hf : ∀ᶠ r in small, 0 < f r) :
    Exact f d ↔ Tendsto (ratio f) small (𝓝 d) := by
  rw [Exact, lower_iff hf, upper_iff hf,tendsto_order]

end DimensionLift
end
