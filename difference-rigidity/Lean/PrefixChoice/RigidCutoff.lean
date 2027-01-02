module
public import PrefixChoice.RigidRemainder

/-!
# A finite stopping test after all equal bases have been grouped
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Taylor

variable {K R I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing R]

namespace Grading

variable (G : Grading K R I)

variable {J : Type} [Fintype J] {d e : K}

omit [IsStrictOrderedRing K] in
theorem op_sum (l : List K) (f : J → R) :
    G.op l (∑ j, f j) = ∑ j, G.op l (f j) := by
  induction l with
  | nil => simp only [op]
  | cons a l ih =>
    simp only [op,ih,diff,map_sum,mul_sum,sum_sub_distrib]

omit [IsStrictOrderedRing K] in
theorem no_high_roots (l : List K) (i : I) (h : ∀ a ∈ l, a < G.wt i) :
    (l.map (G.wt i - ·)).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (h a (by simp)).ne')
      (ih fun x hx => h x (by simp [hx]))

theorem remove (l : List K) (q f : R) (hq : IsUnit q)
    (hl : ∀ a ∈ l, a ≤ d) (hf : G.beyond d f)
    (hb : G.atMost d (q * G.op l f)) : f = 0 := by
  have he : q * G.op l f = 0 := by
    apply G.detect
    intro i
    rcases le_or_gt (G.wt i) d with h | h
    · exact G.high_prod q (G.high_op hf l) i h
    · exact hb i h
  have hz := hq.mul_right_eq_zero.mp he
  apply G.detect
  intro i
  rcases le_or_gt (G.wt i) d with h | h
  · exact hf i h
  have ht := G.read l f i
  rw [hz,map_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left
    (G.no_high_roots l i fun a ha => lt_of_le_of_lt (hl a ha) h)

/-- L are logarithmic series, P are their coefficients, and q is a
common invertible denominator for the Euler derivatives D L.
The cutoff is the coefficient weight plus one denominator weight
per distinct differential step. -/
theorem cutoff (q : R) (l : List K) (P L : J → R)
    (hu : IsUnit q) (hq : G.atMost e q)
    (ht : ∀ j, G.atMost e (q * G.D (L j)))
    (hp : ∀ j, G.atMost d (P j))
    (hl : ∀ a ∈ l, a ≤ d) (he : 0 ≤ e)
    (hw : ∀ j i, G.coef i (P j) ≠ 0 → G.wt i ∈ l)
    (hc : G.beyond (d + l.length * e) (∑ j, P j * L j)) :
    ∑ j, P j * L j = 0 := by
  refine G.remove l _ _ (hu.pow l.length) ?_ hc ?_
  · exact fun a ha => (hl a ha).trans (le_add_of_nonneg_right (by positivity))
  · rw [G.op_sum,mul_sum]
    intro i hi
    rw [map_sum]
    apply sum_eq_zero
    intro j _
    exact G.cleared l hq (ht j) rfl (hp j) (hw j) i hi

end Grading

end Taylor

end PrefixChoice.Rigid
