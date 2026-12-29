import CantorSlopes
import Mathlib.Data.Real.Sqrt

/-!
A distance interval at every centre. Only four initial tests are needed:
the identity and three words ending in the second map. Distances are
Euclidean even though the estimates on the source use the sup metric.
-/
noncomputable section
namespace Critical.Cantor

def square (z x : Point) : ℝ :=
  (x 0-z 0)^2 + (x 1-z 1)^2 + (x 2-z 2)^2

def distance (z x : Point) : ℝ := Real.sqrt (square z x)

variable {K : Set Point}

theorem component_estimate (k : Attractor K) (z x y : Point) (hx : x ∈ K)
    (hy : y ∈ K) (i : Fin 3) :
    |(x i-z i)^2-(y i-z i)^2| ≤ (6+2*|z i|) * dist x y := by
  have a := coord x 0 i
  have b := coord y 0 i
  simp only [Pi.zero_apply,sub_zero] at a b
  have p := k.bounded _ hx
  have q := k.bounded _ hy
  have h : |x i+y i-2*z i| ≤ 6+2*|z i| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (z i),neg_le_abs (z i)]
  rw [show (x i-z i)^2-(y i-z i)^2 = (x i+y i-2*z i)*(x i-y i) by ring,abs_mul]
  exact mul_le_mul h (abs_le.mpr (coord x y i)) (abs_nonneg _) (by positivity)

def bound (z : Point) := 18+2*(|z 0|+|z 1|+|z 2|)

theorem square_lipschitz (k : Attractor K) (z x y : Point) (hx : x ∈ K) (hy : y ∈ K) :
    dist (square z x) (square z y) ≤ bound z * dist x y := by
  have h (i) := abs_le.mp (component_estimate k z x y hx hy i)
  rw [Real.dist_eq,abs_le]
  unfold square bound
  constructor <;> linarith [h 0,h 1,h 2]

def r : ℝ := 3/5000005

theorem drift_data (k : Attractor K) : Leading K drift 0 r := by
  have u := (((Leading.first k).add ((Leading.second k).multiple 5)).add
    ((Leading.last k).multiple 5)).multiple r
  simpa only [mul_zero,add_zero,mul_one] using u

theorem row₀ (k : Attractor K) :
    Leading K (fun x => right x 0) 1 (3/5+5*r) := by
  have u := (((Leading.first k).multiple (3/5)).add
    ((drift_data k).multiple 5)).add (Leading.const 1)
  simpa only [mul_zero,mul_one,add_zero,zero_add] using u

theorem row₁ (k : Attractor K) :
    Leading K (fun x => right x 1) 1 r := by
  have u := (((Leading.second k).multiple (1/2)).add
    (drift_data k)).add (Leading.const 1)
  simp only [mul_zero,add_zero,zero_add] at u
  change Leading K (fun x => x 1/2 + drift x + 1) 1 r
  simpa only [div_eq_mul_inv,one_mul, mul_comm (2:ℝ)⁻¹] using u

theorem row₂ (k : Attractor K) :
    Leading K (fun x => right x 2) 1 r := by
  have u := (((Leading.last k).multiple (45/101)).add
    (drift_data k)).add (Leading.const 1)
  simpa only [mul_zero,add_zero,zero_add] using u

def test (n : ℕ) (z : Point) : ℝ :=
  2*((3/5)^n-z 0)*((3/5)^n*(3/5+5*r)) +
  2*((1/2)^n-z 1)*((1/2)^n*r) +
  2*((45/101)^n-z 2)*((45/101)^n*r)

theorem some_test (z : Point) :
    -2 * z 0 ≠ 0 ∨ ∃ n : ℕ, n ≤ 2 ∧ test n z ≠ 0 := by
  by_contra! bad
  obtain ⟨e,h⟩ := bad
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  norm_num [test,r] at a b c
  linarith

theorem start_data (k : Attractor K) (z : Point) :
    ∃ a, Leading K (square z) a (-2*z 0) := by
  have u := (((Leading.first k).square (z 0)).add
    ((Leading.second k).square (z 1))).add ((Leading.last k).square (z 2))
  rw [show -2*z 0 = 2*(0-z 0)*1 + 2*(0-z 1)*0 + 2*(0-z 2)*0 by ring]
  exact ⟨_,u⟩

theorem test_data (k : Attractor K) (z : Point) (n : ℕ) :
    ∃ a, Leading K (square z ∘ shrink n ∘ right) a (test n z) := by
  have p := ((row₀ k).multiple ((3/5)^n)).square (z 0)
  have q := ((row₁ k).multiple ((1/2)^n)).square (z 1)
  have s := ((row₂ k).multiple ((45/101)^n)).square (z 2)
  have u := (p.add q).add s
  simp only [mul_one] at u
  exact ⟨_,u⟩

theorem square_interval (k : Attractor K) (z : Point) :
    ∃ u v, u < v ∧ Set.Icc u v ⊆ square z '' K := by
  have p : 0 < bound z := by unfold bound; positivity
  rcases some_test z with u | ⟨n,_,v⟩
  · obtain ⟨a,h⟩ := start_data k z
    exact h.interval k u p (fun x hx y hy => square_lipschitz k z x y hx hy)
  · obtain ⟨a,h⟩ := test_data k z n
    have m : Set.MapsTo (shrink n ∘ right) K K := (k.shrinks n).comp k.in_right
    have b : ∀ x ∈ K, ∀ y ∈ K,
        dist (square z (shrink n (right x))) (square z (shrink n (right y))) ≤
          bound z * dist x y := by
      intro x hx y hy
      refine (square_lipschitz k z _ _ (m hx) (m hy)).trans ?_
      apply mul_le_mul_of_nonneg_left _ p.le
      exact (shrink_dist n _ _).trans ((right_dist x y).trans
        (by linarith [dist_nonneg (x := x) (y := y)]))
    obtain ⟨c,d,lt,sub⟩ := h.interval k v p b
    refine ⟨c,d,lt,sub.trans ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,m hx,rfl⟩

theorem every_centre (k : Attractor K) (z : Point) :
    ∃ u v, 0 ≤ u ∧ u < v ∧ Set.Icc u v ⊆ distance z '' K := by
  obtain ⟨a,b,ab,sub⟩ := square_interval k z
  have ha : 0 ≤ a := by
    obtain ⟨x,_,eq⟩ := sub (show a ∈ Set.Icc a b from ⟨le_rfl,ab.le⟩)
    rw [← eq]
    unfold square
    positivity
  refine ⟨_,_,Real.sqrt_nonneg a,Real.sqrt_lt_sqrt ha ab,?_⟩
  rintro t ⟨lo,hi⟩
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans lo
  have u : t^2 ∈ Set.Icc a b := by
    constructor
    · exact (Real.sq_sqrt ha).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) lo 2)
    · exact (pow_le_pow_left₀ ht hi 2).trans_eq (Real.sq_sqrt (ha.trans ab.le))
  obtain ⟨x,hx,e⟩ := sub u
  exact ⟨x,hx,by rw [distance,e,Real.sqrt_sq ht]⟩

end Critical.Cantor
