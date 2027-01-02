module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Turning the critical long-long coefficient into a diagonal entry

For the two active digits the residue map evaluates F(T+s,s) at a bit
s, retaining its constant and linear coefficients in T. Multiplication
by T modulo T² lifts to a *single* operation on the physical monomials.
The resulting shear diagonalizes the crossed channel including its
extra long-long entry. Weights are checked on the support of that lift.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Lift

open Matrix
variable {K : Type*} [CommRing K]

/-- Coefficients of 1, X, Y, XY in this order. -/
abbrev Poly (K : Type*) := Fin 4 → K

def value (s : K) (x : Poly K) : K := x 0 + (x 1 + x 2)*s + x 3*s^2

def slope (s : K) (x : Poly K) : K := x 1 + x 3*s

def raise (x : Poly K) : Poly K :=
  let d := x 1 + x 2 + x 3
  ![0, x 0, -x 0 - d, d]

theorem value_raise {s : K} (hs : s^2 = s) (x : Poly K) :
    value s (raise x) = 0 := by
  simp [value, raise, hs]
  ring

theorem slope_raise {s : K} (hs : s^2 = s) (x : Poly K) :
    slope s (raise x) = value s x := by
  simp [value, slope, raise, hs]
  ring

/-- Coefficients of the actual lift on the four monomials. -/
def liftMatrix : Matrix (Fin 4) (Fin 4) K :=
  !![0,0,0,0; 1,0,0,0; -1,-1,-1,-1; 0,1,1,1]

theorem matrix_raise (x : Poly K) : (liftMatrix (K := K)).mulVec x = raise x := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, liftMatrix, raise] <;> ring

theorem cost_raise {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b r : R) (ha : 0 ≤ a) (hb : a ≤ b) (hr : b ≤ r)
    (i j : Fin 4) (h : liftMatrix (K := K) i j ≠ 0) :
    ![0,a,b,a+b] i ≤ ![0,a,b,a+b] j + r := by
  fin_cases i <;> fin_cases j <;> simp [liftMatrix] at h ⊢ <;> linarith

abbrev Input (K : Type*) := Poly K × Poly K

def shear (k : K) (x : Input K) : Input K :=
  (x.1 - k • raise x.2, x.2)

theorem shear_inv (k : K) (x : Input K) : shear (-k) (shear k x) = x := by
  simp [shear]

/-- Coordinates 1, d, u, du after the long-digit map, with the short
bit as a spectator. -/
def channel (s : K) (x : Input K) : Poly K :=
  ![value s x.1, slope s x.1, value s x.2, slope s x.2]

def reduceChannel (k : K) (a : Poly K) : Poly K :=
  ![a 0, a 1-k*a 2, a 2, a 3]

theorem channel_shear {s : K} (hs : s^2 = s) (k : K) (x : Input K) :
    channel s (shear k x) = reduceChannel k (channel s x) := by
  have hv : value s (x.1 - k • raise x.2) =
      value s x.1 - k * value s (raise x.2) := by
    simp [value]
    ring
  have hd : slope s (x.1 - k • raise x.2) =
      slope s x.1 - k * slope s (raise x.2) := by
    simp [slope]
    ring
  simp [channel, shear, reduceChannel, hv, hd, value_raise hs, slope_raise hs]

def twisted (g : K) (a b : Poly K) : K :=
  a 0*b 0 + g*a 1*b 1 + a 1*b 2 + a 2*b 1 + a 3*b 3

def diagonal (g k : K) (a b : Poly K) : K :=
  a 0*b 0 + g*a 1*b 1 - k*a 2*b 2 + a 3*b 3

theorem channel_eliminate {g k : K} (hk : g*k = 1) (a b : Poly K) :
    twisted g (reduceChannel k a) (reduceChannel k b) = diagonal g k a b := by
  simp [twisted, reduceChannel, diagonal]
  linear_combination (k*a 2*b 2 - a 1*b 2 - a 2*b 1) * hk

theorem physical_eliminate {g k s t : K} (hk : g*k = 1)
    (hs : s^2 = s) (ht : t^2 = t) (x y : Input K) :
    twisted g (channel s (shear k x)) (channel t (shear k y)) =
    diagonal g k (channel s x) (channel t y) := by
  rw [channel_shear hs, channel_shear ht, channel_eliminate hk]

/-- In characteristic two the four entries factor as a pair of
two-entry diagonals. -/
theorem diagonal_product {g k : K} (hk : g*k = 1) (hc : (2 : K) = 0)
    (a b : Poly K) :
    diagonal g k a b =
      (a 0*b 0 + g*a 1*b 1) - k*(a 2*b 2 + g*a 3*b 3) := by
  unfold diagonal
  linear_combination a 3*b 3 * hk + a 3*b 3 * hc

end TriplePrice.Lift
