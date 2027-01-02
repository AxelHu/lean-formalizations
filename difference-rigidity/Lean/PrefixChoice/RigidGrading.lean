module
public import PrefixChoice.RigidContraction

/-!
# An Euler derivative on series with grouped exponents
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Taylor

variable {K R I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing R]

/-- The indices are the grouped monomials. Several splittings of a
group can contribute to its coefficient, with the same total weight. -/
structure Grading (K R I : Type) [Field K] [LinearOrder K] [CommRing R] where
  wt : I → K
  nonneg : ∀ i, 0 ≤ wt i
  coef : I → R →+ K
  detect : ∀ f, (∀ i, coef i f = 0) → f = 0
  pairs : I → Finset (I × I)
  split : ∀ i p, p ∈ pairs i → wt p.1 + wt p.2 = wt i
  product : ∀ i f g, coef i (f * g) =
    ∑ p ∈ pairs i, coef p.1 f * coef p.2 g
  scalar : K →+* R
  scale : ∀ i a f, coef i (scalar a * f) = a * coef i f
  D : R →+ R
  diagonal : ∀ i f, coef i (D f) = wt i * coef i f
  leibniz : ∀ f g, D (f*g) = D f*g + f*D g

namespace Grading

variable (G : Grading K R I)

def atMost (d : K) (f : R) := ∀ i, d < G.wt i → G.coef i f = 0

def beyond (d : K) (f : R) := ∀ i, G.wt i ≤ d → G.coef i f = 0

def diff (a : K) (f : R) := G.D f - G.scalar a * f

def op : List K → R → R
  | [], f => f
  | a::l, f => G.diff a (op l f)

omit [IsStrictOrderedRing K] in
theorem read_diff (a : K) (f : R) (i : I) :
    G.coef i (G.diff a f) = (G.wt i - a) * G.coef i f := by
  rw [diff,map_sub,G.diagonal,G.scale,sub_mul]

omit [IsStrictOrderedRing K] in
theorem read (l : List K) (f : R) (i : I) :
    G.coef i (G.op l f) = (l.map (G.wt i - ·)).prod * G.coef i f := by
  induction l with
  | nil => simp [op]
  | cons a l ih => rw [op,G.read_diff,ih,List.map_cons,List.prod_cons,mul_assoc]

omit [IsStrictOrderedRing K] in
theorem vanishes (l : List K) (f : R)
    (h : ∀ i, G.coef i f ≠ 0 → G.wt i ∈ l) : G.op l f = 0 := by
  apply G.detect
  intro i
  rw [G.read]
  by_cases hz : G.coef i f = 0
  · rw [hz,mul_zero]
  have hn : (l.map (G.wt i - ·)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨G.wt i, h i hz, sub_self _⟩)
  rw [hn,zero_mul]

end Grading

end Taylor

end PrefixChoice.Rigid
