module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Concave integer rewards

A supporting line through the two neighboring values of a concave
reward proves Jensen for a balanced division into arbitrary arity.
It is also a supporting line for the next integer reward, even when
the multiplier exceeds the arity.
-/

@[expose] public section
namespace CantorModuli
open Finset

def Concave (f : ℕ → ℚ) := ∀ x : ℕ, ∃ a : ℚ, ∀ y : ℕ,
  f y ≤ f x + (↑y - ↑x)*a

def slope (f : ℕ → ℚ) (x : ℕ) := f (x+1) - f x

def occupied (n : ℕ) : ℚ := if n = 0 then 0 else 1

theorem occupied_concave : Concave occupied := by
  intro x
  by_cases h : x = 0
  · refine ⟨1,fun y => ?_⟩
    by_cases hy : y = 0
    · simp [hy,h]
    simpa [occupied,hy,h] using (show (1:ℚ) ≤ y from by exact_mod_cast
      (show 1 ≤ y by omega))
  · refine ⟨0,fun y => ?_⟩
    by_cases hy : y = 0 <;> simp [occupied,h,hy]

theorem Concave.adjacent {f : ℕ → ℚ} (hf : Concave f) (x y : ℕ) :
    f y ≤ f x + (↑y - ↑x) * slope f x := by
  rcases Nat.lt_or_ge x y with right | left
  · obtain ⟨b,hb⟩ := hf (x+1)
    have e := hb x
    have u := hb y
    rw [Nat.cast_add,Nat.cast_one] at e u
    have h : b ≤ slope f x := by unfold slope; linarith only [e]
    have pos : (0:ℚ) ≤ y - (↑x+1:ℚ) := sub_nonneg.mpr (by exact_mod_cast right)
    have hb' := mul_le_mul_of_nonneg_left h pos
    unfold slope at hb' ⊢
    linarith only [hb',u]
  · obtain ⟨a,ha⟩ := hf x
    have e := ha (x+1)
    rw [Nat.cast_add,Nat.cast_one] at e
    have h : slope f x ≤ a := by unfold slope; linarith only [e]
    have neg : (↑y:ℚ) - x ≤ 0 := sub_nonpos.mpr (by exact_mod_cast left)
    exact (ha y).trans (add_le_add_right (mul_le_mul_of_nonpos_left h neg) _)

structure Rule where
  src : ℕ
  dst : ℕ
  hsrc : 0 < src
  hdst : 0 < dst

namespace Rule

variable (d : Rule)

def low (x : ℕ) := d.src * x / d.dst

def extra (x : ℕ) := d.src * x % d.dst

def split (x i : ℕ) := d.low x + if i < d.extra x then 1 else 0

theorem total (x : ℕ) : d.dst * d.low x + d.extra x = d.src * x :=
  Nat.div_add_mod _ _

theorem rem_lt (x : ℕ) : d.extra x < d.dst := Nat.mod_lt _ d.hdst

theorem sum_split (x : ℕ) : (∑ i ∈ range d.dst, d.split x i) = d.src * x := by
  have hf : (range d.dst).filter (fun i => i < d.extra x) = range (d.extra x) := by
    ext i
    simp only [mem_filter,mem_range]
    have := d.rem_lt x
    omega
  unfold split
  rw [sum_add_distrib,← sum_filter,hf]
  simpa using d.total x

theorem one_of_two (x i : ℕ) : d.split x i = d.low x ∨ d.split x i = d.low x + 1 := by
  unfold split
  split <;> simp

def mean (f : ℕ → ℚ) : ℚ := (∑ i ∈ range d.dst, f i) / d.dst

def step (f : ℕ → ℚ) (x : ℕ) := d.mean (fun i => f (d.split x i))

theorem pos : 0 < (d.dst:ℚ) := by exact_mod_cast d.hdst

theorem lin_mean {v : ℕ → ℕ} {x : ℕ} (hv : ∑ i ∈ range d.dst, v i = d.src*x)
    (a b c : ℚ) :
    d.mean (fun i => a + (↑(v i) - b)*c) = a + (d.src * (x:ℚ)/d.dst - b)*c := by
  have h : (∑ i ∈ range d.dst, (v i:ℚ)) = d.src * (x:ℚ) := by exact_mod_cast hv
  unfold mean
  rw [sum_add_distrib,← sum_mul, sum_sub_distrib, h, sum_const, sum_const, card_range]
  simp only [nsmul_eq_mul]
  rw [div_eq_iff d.pos.ne']
  field_simp [d.pos.ne']

theorem exact_mean (f : ℕ → ℚ) (x : ℕ) :
    d.step f x = f (d.low x) +
      (d.src*(x:ℚ)/d.dst - d.low x) * slope f (d.low x) := by
  rw [← d.lin_mean (d.sum_split x)]
  unfold step mean
  congr 1
  apply sum_congr rfl
  intro i _
  rcases d.one_of_two x i with he | he
  · simp [he]
  dsimp only
  rw [he, Nat.cast_add,Nat.cast_one]
  unfold slope
  ring

theorem mean_le {f : ℕ → ℚ} (hf : Concave f)
    {v : ℕ → ℕ} {x : ℕ} (hv : ∑ i ∈ range d.dst, v i = d.src*x) (k : ℕ) :
    d.mean (fun i => f (v i)) ≤ f k + (d.src*(x:ℚ)/d.dst - k) * slope f k := by
  rw [← d.lin_mean hv]
  apply div_le_div_of_nonneg_right _ d.pos.le
  exact sum_le_sum fun i _ => hf.adjacent k (v i)

theorem maximal {f : ℕ → ℚ} (hf : Concave f)
    {v : ℕ → ℕ} {x : ℕ} (hv : ∑ i ∈ range d.dst, v i = d.src*x) :
    d.mean (fun i => f (v i)) ≤ d.step f x := by
  rw [d.exact_mean]
  exact d.mean_le hf hv _

theorem preserves {f : ℕ → ℚ} (hf : Concave f) : Concave (d.step f) := by
  intro x
  refine ⟨d.src / (d.dst:ℚ) * slope f (d.low x),fun y => ?_⟩
  rw [d.exact_mean f x]
  refine (d.mean_le hf (d.sum_split y) (d.low x)).trans ?_
  apply le_of_eq
  simp only [div_eq_mul_inv]
  ring

end Rule
end CantorModuli
