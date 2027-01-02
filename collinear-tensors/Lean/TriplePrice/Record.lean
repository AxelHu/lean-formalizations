module
public import TriplePrice.Pinning

/-!
# Minor weights for a family of columns

A finite index i represents an independent column subset, with size k i,
incidence d i, and unshifted determinant cost c i. A minimizing minor at
each size witnesses sharpness, even with tied costs or zero masses.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Record

open Finset
open scoped Classical
variable {I J Y R : Type*} [Fintype I] [Fintype J] [Fintype Y] [LinearOrder J]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def probability (k : I → J) (x : I → R) (j : J) : R :=
  ∑ i, if j ≤ k i then x i else 0

def law (d : I → Y → R) (x : I → R) (y : Y) : R :=
  ∑ i, x i * d i y

def price (d : I → Y → R) (c : I → R) (z : Y → R) (i : I) : R :=
  c i + ∑ y, d i y * z y

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pair_prefix (k : I → J) (x : I → R) (s : J → R) :
    ∑ j, probability k x j * s j = ∑ i, x i * Pin.initialSum s (k i) := by
  simp only [probability, Pin.initialSum, sum_mul, mul_sum]
  rw [sum_comm]
  simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pair_law (d : I → Y → R) (c x : I → R) (z : Y → R) :
    (∑ i, x i * c i) + (∑ y, law d x y * z y) = ∑ i, x i * price d c z i := by
  simp only [price, law, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (f := fun y i => x i * (d i y * z y))]

theorem weak (k : I → J) (d : I → Y → R) (c x : I → R) (z : Y → R)
    (s : J → R) (hx : ∀ i, 0 ≤ x i)
    (hm : ∀ i, Pin.initialSum s (k i) ≤ price d c z i) :
    ∑ j, probability k x j * s j ≤ (∑ i, x i * c i) + ∑ y, law d x y * z y := by
  rw [pair_prefix, pair_law]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hm i) (hx i))

def concentrate (f : J → I) (h : J → R) (i : I) : R :=
  ∑ j, if f j = i then h j else 0

omit [LinearOrder J] [LinearOrder R] [IsStrictOrderedRing R] in
theorem pair_concentrate (f : J → I) (h : J → R) (u : I → R) :
    ∑ i, concentrate f h i * u i = ∑ j, h j * u (f j) := by
  simp only [concentrate, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Concentrating the size masses on the chosen minors produces an actual
family of weights, with the original probability tails and the exact cost. -/
theorem sharp (k : I → J) (d : I → Y → R) (c : I → R) (z : Y → R)
    (s h : J → R) (hh : ∀ j, 0 ≤ h j)
    (f : J → I) (hk : ∀ j, k (f j) = j)
    (hf : ∀ j, price d c z (f j) = Pin.initialSum s j) :
    ∃ x : I → R, (∀ i, 0 ≤ x i) ∧ probability k x = Pin.tail h ∧
      (∑ i, x i * c i) + (∑ y, law d x y * z y) = ∑ j, Pin.tail h j * s j := by
  refine ⟨concentrate f h, ?_, ?_, ?_⟩
  · intro i
    apply sum_nonneg
    intro j _
    split
    · exact hh j
    · exact le_rfl
  · funext j
    have hp := pair_concentrate f h (fun i => if j ≤ k i then 1 else 0)
    simpa [probability, Pin.tail, hk] using hp
  · rw [pair_law, pair_concentrate, ← Pin.flip_sum]
    simp_rw [hf]

end TriplePrice.Record
