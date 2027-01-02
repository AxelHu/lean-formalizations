module
public import PrefixChoice.RigidEuler

/-!
# Exact weight control after clearing the common denominator
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Taylor

variable {K R I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing R]

namespace Grading

variable (G : Grading K R I)

variable {q L t P : R} {d e : K}

theorem advance_low (a : K) {r : R} {n : ℕ}
    (hq : G.atMost e q) (ht : G.atMost e t) (hp : G.atMost d P)
    (hr : G.atMost (d + n*e) r) :
    G.atMost (d + ((n : K)+1)*e) (G.advance a q t P r n) := by
  have ha := G.low_prod (G.low_prod (G.low_pow hq n) hp) ht
  have hb := G.low_prod hq (G.low_diff hr a)
  have hc := G.low_scale (G.low_prod (G.low_deriv hq) hr) n
  rw [show (n : K)*e + d + e = d + ((n : K)+1)*e by ring] at ha
  rw [show e + (d+(n : K)*e) = d + ((n : K)+1)*e by ring] at hb hc
  exact G.low_sub (G.low_add ha hb) hc

theorem remainder (l : List K) (hq : G.atMost e q) (ht : G.atMost e t)
    (hL : q * G.D L = t) (hp : G.atMost d P) :
    ∃ r : R, G.atMost (d + l.length * e) r ∧
      q^l.length * G.op l (P*L) = q^l.length * G.op l P * L + r := by
  induction l with
  | nil => exact ⟨0,G.low_zero _,by simp [op]⟩
  | cons a l ih =>
    obtain ⟨r,hr,h⟩ := ih
    refine ⟨G.advance a q t (G.op l P) r l.length,?_,G.advance_eq a hL h⟩
    rw [List.length_cons,Nat.cast_succ]
    exact G.advance_low a hq ht (G.low_op hp _) hr

theorem cleared (l : List K) (hq : G.atMost e q) (ht : G.atMost e t)
    (hL : q * G.D L = t) (hp : G.atMost d P)
    (hw : ∀ i, G.coef i P ≠ 0 → G.wt i ∈ l) :
    G.atMost (d + l.length * e) (q^l.length * G.op l (P*L)) := by
  obtain ⟨r,hr,h⟩ := G.remainder l hq ht hL hp
  rwa [h,G.vanishes l _ hw,mul_zero,zero_mul,zero_add]

end Grading

end Taylor

end PrefixChoice.Rigid
