import RenewalWindows
import Mathlib.Algebra.Group.WithOne.Defs

/-! The sliding estimates for a countable label law with values in
an arbitrary semigroup. Adjoining a unit makes left multiplication
a faithful representation even without cancellation. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal.Window

variable {A S : Type*} [Semigroup S] (g : A → S)

/-- Ordered semigroup product. The new unit is used for the empty list. -/
def value (u : List A) := (u.map (fun a => (g a : WithOne S))).prod

def left (a : A) (x : WithOne S) := (g a : WithOne S) * x

theorem act_value (u : List A) (x : WithOne S) :
    branch (left g) u x = value g u * x := by
  induction u with
  | nil => simp [branch,value]
  | cons a u ih =>
    rw [branch,Function.comp_apply,ih]
    simp only [left,value,List.map_cons,List.prod_cons,mul_assoc]

theorem faithful (u v : List A) :
    branch (left g) u = branch (left g) v ↔ value g u = value g v := by
  constructor
  · intro h
    simpa only [act_value,mul_one] using congrFun h (1 : WithOne S)
  intro h
  funext x
  rw [act_value,act_value,h]

/-- Nonempty lists evaluate to actual elements of the original semigroup. -/
theorem value_cons (a : A) (u : List A) : ∃ x : S, value g (a :: u) = (x : WithOne S) := by
  induction u generalizing a with
  | nil => exact ⟨g a,by simp [value]⟩
  | cons b u ih =>
    obtain ⟨x,h⟩ := ih b
    refine ⟨g a * x,?_⟩
    change (g a : WithOne S) * value g (b :: u) = _
    rw [h,WithOne.coe_mul]

variable [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem view_value (i : ℕ) (u v : List A) :
    view (left g) i u = view (left g) i v ↔ value g u = value g v ∧ u.take i = v.take i := by
  rw [view_eq,faithful]

/-- Entropy of the actual product values. No measurable structure on S is used. -/
def productBits (p : Measure A) (n : ℕ) : ℝ :=
  ∫ u, bits ((draw p n).real {v | value g v = value g u}) ∂draw p n

omit [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure p] in
theorem product_eq (p : Measure A) (n : ℕ) :
    productBits g p n = positionBits p (left g) n := by
  simp only [productBits,positionBits,faithful]

/-- All labels of positive probability are allowed. They need not be
distinct as semigroup elements. For a law on a semigroup take g = id. -/
theorem semigroup (cost : FiniteLetters p) :
    let h := rateBits p (left g)
    Tendsto (fun n => productBits g p n / n) atTop (𝓝 h) ∧
    letterH p - h = sSup {x | ∃ j i : ℕ, i < j ∧ x = d p (left g) j i} ∧
    (h = letterH p ↔ ∀ u v, 0 < probability p u → 0 < probability p v →
      u.length = v.length → value g u = value g v → u = v) ∧
    ∀ u v, 0 < probability p u → 0 < probability p v →
      u.length = v.length → value g u = value g v → u ≠ v →
      let δ := charge (probability p u) (probability p v)
      0 < δ ∧ δ ≤ letterH p - h ∧
      ∀ n, ((n+1-u.length : ℕ) : ℝ) * δ ≤ n * letterH p - productBits g p n := by
  refine ⟨?_,loss_sup cost _,?_,?_⟩
  · simp only [product_eq]
    exact rate_limit cost _
  · simp only [free_rate_iff cost,FreeOnSupport,faithful]
  intro u v a b len eq ne
  have same := (faithful g u v).mpr eq
  refine ⟨charge_pos a b,collision_loss cost a b len same ne,fun n => ?_⟩
  rw [product_eq]
  exact collision_window cost a b len same ne n

end Renewal.Window
end
