module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Additive real levels on a ring

An element can meet every bound (e.g. zero). In the application the
elements are functions of digits, with interpolation costs for the variables.
The ring can therefore have zero divisors.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


structure Level (R : Type*) [CommRing R] where
  ok : R → ℝ → Prop
  zero : ∀ a, ok 0 a
  one : ok 1 0
  mono : ∀ {x a b}, ok x a → b ≤ a → ok x b
  sub : ∀ {x y a}, ok x a → ok y a → ok (x-y) a
  mul : ∀ {x y a b}, ok x a → ok y b → ok (x*y) (a+b)

namespace Level
variable (H : Level R) {x y : R} {a b c : ℝ} {I : Type*}

theorem neg (hx : H.ok x a) : H.ok (-x) a := by
  simpa using H.sub (H.zero a) hx

theorem add (hx : H.ok x a) (hy : H.ok y a) : H.ok (x+y) a := by
  simpa using H.sub hx (H.neg hy)

theorem times (hx : H.ok x a) (hy : H.ok y b) (h : c ≤ a+b) :
    H.ok (x*y) c := H.mono (H.mul hx hy) h

theorem product (hx : H.ok x 0) (hy : H.ok y 0) :
    H.ok (x*y) 0 := H.times hx hy (by simp)

theorem power (hx : H.ok x a) (n : ℕ) : H.ok (x^n) (n*a) := by
  induction n with
  | zero => simpa using H.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact H.mul ih hx

theorem power_zero (hx : H.ok x 0) (n : ℕ) : H.ok (x^n) 0 := by
  simpa using H.power hx n

theorem natural (n : ℕ) : H.ok n 0 := by
  induction n with
  | zero => simpa using H.zero 0
  | succ n ih => simpa using H.add ih H.one

theorem near (ha : 0 ≤ a) (hx : H.ok (x-1) a) : H.ok x 0 := by
  simpa using H.add (H.mono hx ha) H.one

theorem sum {t : Finset I} {f : I → R} (h : ∀ i ∈ t, H.ok (f i) a) :
    H.ok (∑ i ∈ t, f i) a := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.zero a
  | insert i t hi ih =>
    rw [sum_insert hi]
    exact H.add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {t : Finset I} {f : I → R} {d : I → ℝ} (h : ∀ i ∈ t, H.ok (f i) (d i)) :
    H.ok (∏ i ∈ t, f i) (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.one
  | insert i t hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact H.mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod_zero {t : Finset I} {f : I → R} (h : ∀ i ∈ t, H.ok (f i) 0) :
    H.ok (∏ i ∈ t, f i) 0 := by
  simpa using H.prod (d := fun _ => 0) h

theorem near_mul {x' y' : R} (h : H.ok (x-x') a) (k : H.ok (y-y') a)
    (hx : H.ok x' 0) (hy : H.ok y 0) : H.ok (x*y - x'*y') a := by
  rw [show x*y - x'*y' = (x-x')*y + x'*(y-y') by ring]
  exact H.add (H.times h hy (by simp)) (H.times hx k (by simp))

theorem near_one (ha : 0 ≤ a) (hx : H.ok (x-1) a) (hy : H.ok (y-1) a) :
    H.ok (x*y-1) a := by
  simpa using H.near_mul hx hy H.one (H.near ha hy)

theorem near_pow (ha : 0 ≤ a) (hx : H.ok (x-1) a) (n : ℕ) :
    H.ok (x^n-1) a := by
  induction n with
  | zero => simpa using H.zero a
  | succ n ih =>
    rw [pow_succ]
    exact H.near_one ha ih hx

theorem near_prod {t : Finset I} {f : I → R} (ha : 0 ≤ a)
    (h : ∀ i ∈ t, H.ok (f i-1) a) : H.ok ((∏ i ∈ t, f i)-1) a := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.zero a
  | insert i t hi ih =>
    rw [prod_insert hi]
    exact H.near_one ha (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod_diff {t : Finset I} {f g : I → R} (ha : 0 ≤ a)
    (h : ∀ i ∈ t, H.ok (f i - g i) a) (hg : ∀ i ∈ t, H.ok (g i) 0) :
    H.ok ((∏ i ∈ t, f i) - ∏ i ∈ t, g i) a := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.zero a
  | insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hj (j) (hjt : j ∈ t) : j ∈ insert i t := mem_insert_of_mem hjt
    have hi' : H.ok (f i) 0 := by
      simpa using H.add (H.mono (h i (mem_insert_self ..)) ha) (hg i (mem_insert_self ..))
    rw [mul_comm (f i), mul_comm (g i)]
    exact H.near_mul (ih (fun j he => h j (hj j he)) (fun j he => hg j (hj j he)))
      (h i (mem_insert_self ..)) (H.prod_zero fun j he => hg _ (hj j he)) hi'

end Level
end TriplePrice.Charged
