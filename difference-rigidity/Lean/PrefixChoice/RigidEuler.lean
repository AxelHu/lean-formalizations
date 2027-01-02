module
public import PrefixChoice.RigidFiltration
public import Mathlib.Tactic.LinearCombination

/-!
# Clearing one logarithmic derivative and its higher iterates
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Taylor

variable {K R I : Type} [Field K] [LinearOrder K] [CommRing R]

namespace Grading

variable (G : Grading K R I)

theorem derive_power (q : R) (n : ℕ) :
    q * G.D (q^n) = n * G.D q * q^n := by
  induction n with
  | zero =>
    have h := G.leibniz 1 1
    rw [one_mul,mul_one,one_mul] at h
    simp [show G.D 1 = 0 from add_eq_left.mp h.symm]
  | succ n ih =>
    rw [pow_succ,G.leibniz,Nat.cast_succ]
    linear_combination q * ih

def advance (a : K) (q t P r : R) (n : ℕ) : R :=
  q^n * P * t + q * G.diff a r - n * (G.D q * r)

theorem advance_eq (a : K) {q L t P r X : R} {n : ℕ}
    (ht : q * G.D L = t) (hx : q^n * X = q^n * P * L + r) :
    q^(n+1) * G.diff a X = q^(n+1) * G.diff a P * L + G.advance a q t P r n := by
  have hd := congrArg G.D hx
  rw [map_add,G.leibniz,G.leibniz,G.leibniz] at hd
  rw [advance,pow_succ,diff,diff,diff]
  linear_combination q * hd - (X-P*L) * G.derive_power q n +
    q^n * P * ht - (n * G.D q + G.scalar a * q) * hx

end Grading

end Taylor

end PrefixChoice.Rigid
