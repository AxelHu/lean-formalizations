import BinaryCode
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Actual Bernoulli distributions from infinite product measures, also
allowing the probabilities at successive levels to vary. -/
noncomputable section
namespace Critical.Cantor.Tree
open MeasureTheory
open scoped NNReal ENNReal

variable {K : Set Point}

def draw (k : Attractor K) (p : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (p n)] :
    Measure Point := (Measure.infinitePi p).map (code k)

theorem drawn_prob (k : Attractor K) (p : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (p n)] : IsProbabilityMeasure (draw k p) :=
  Measure.isProbabilityMeasure_map (code_cont k).measurable.aemeasurable

theorem cylinder_product (k : Attractor K) (p : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (p n)] (w : List Bool) :
    (draw k p).real (cyl K w) =
      ∏ i ∈ Finset.range w.length, (p i).real {w.getD i false} := by
  rw [Measure.real_def,draw,Measure.map_apply (code_cont k).measurable
    (measurable_cyl k w),code_preimage,box,
    Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _),ENNReal.toReal_prod]
  rfl

theorem next_mass (k : Attractor K) (p : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (p n)] (w : List Bool) (u : Bool) :
    (draw k p).real (cyl K (w++[u])) =
      (p w.length).real {u} * (draw k p).real (cyl K w) := by
  rw [cylinder_product,cylinder_product,List.length_append,List.length_singleton,
    Finset.prod_range_succ,mul_comm]
  have tail : (w++[u]).getD w.length false = u := by
    rw [get_digit (by simp),List.getElem_append_right le_rfl]
    simp
  rw [tail]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have b := Finset.mem_range.mp hi
  rw [get_digit (by simp; omega),get_digit b,List.getElem_append_left b]

theorem draw_balanced (k : Attractor K) (p : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (p n)] {a : ℝ}
    (h : ∀ n, ∀ i : Bool, a ≤ (p n).real {i}) : Balanced K (draw k p) a where
  total := by
    have e := cylinder_product k p []
    simpa using e
  lower w i := by
    rw [next_mass]
    exact mul_le_mul_of_nonneg_right (h w.length i) measureReal_nonneg

def coin (p : NNReal) (hp : p ≤ 1) := (PMF.bernoulli p hp).toMeasure

instance coin_prob (p : NNReal) (hp : p ≤ 1) : IsProbabilityMeasure (coin p hp) := by
  unfold coin
  infer_instance

theorem coin_right (p : NNReal) (hp : p ≤ 1) : (coin p hp).real {true} = (p:ℝ) := by
  rw [Measure.real_def,coin,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.bernoulli_apply,ENNReal.coe_toReal]
  rfl

theorem coin_left (p : NNReal) (hp : p ≤ 1) : (coin p hp).real {false} = 1-(p:ℝ) := by
  rw [Measure.real_def,coin,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.bernoulli_apply,ENNReal.coe_toReal,Bool.cond_false,NNReal.coe_sub hp,NNReal.coe_one]

def bernoulli (k : Attractor K) (p : NNReal) (hp : p ≤ 1) :=
  draw k (fun _ => coin p hp)

theorem bernoulli_prob (k : Attractor K) (p : NNReal) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulli k p hp) := drawn_prob k _

theorem bernoulli_balanced (k : Attractor K) (p : NNReal) (hp : p ≤ 1) {a : ℝ}
    (lo : a ≤ (p:ℝ)) (hi : a ≤ 1-(p:ℝ)) : Balanced K (bernoulli k p hp) a := by
  apply draw_balanced
  intro n i
  cases i
  · simpa only [coin_left] using hi
  · simpa only [coin_right] using lo

end Critical.Cantor.Tree
