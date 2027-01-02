module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Localizing the graded interchange on a path

Only additivity in the first variable is used.  The formula holds in
arbitrary abelian degree groups and does not invert the group order.
The output factor depends on the full vector of prefix degrees and the
present word letter, which are available after block separation.
-/

@[expose] public section
namespace TriplePrice.Interleave

open Finset

variable {Γ U I J : Type*} [AddCommGroup Γ] [CommMonoid U]
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

def running (g : I → J → Γ) (j : J) (u : I) : Γ :=
  ∑ i with i ≤ j, g u i

def factor (χ : Γ → Γ → U) (p x : I → Γ) : U :=
  ∏ u, ∏ v with u < v, χ (-p u) (x v)

omit [LinearOrder I] [Fintype I] in
theorem suffix (g : I → J → Γ) (hg : ∀ u, ∑ i, g u i = 0) (j : J) (u : I) :
    ∑ i with j < i, g u i = -running g j u := by
  have h := sum_filter_add_sum_filter_not univ (fun i => i ≤ j) (g u)
  simp only [not_le, hg] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

omit [LinearOrder J] [Fintype J] in
theorem map_sum (χ : Γ → Γ → U)
    (hz : ∀ a, χ 0 a = 1)
    (ha : ∀ x y a, χ (x+y) a = χ x a * χ y a)
    (f : J → Γ) (s : Finset J) (a : Γ) :
    χ (∑ i ∈ s, f i) a = ∏ i ∈ s, χ (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | @insert j s hj ih => rw [sum_insert hj, prod_insert hj, ha, ih]

theorem local_factorization (χ : Γ → Γ → U)
    (hz : ∀ a, χ 0 a = 1)
    (ha : ∀ x y a, χ (x+y) a = χ x a * χ y a)
    (g : I → J → Γ) (hg : ∀ u, ∑ i, g u i = 0) :
    (∏ u, ∏ v with u < v, ∏ j, ∏ i with j < i, χ (g u i) (g v j)) =
      ∏ j, factor χ (running g j) (fun v => g v j) := by
  unfold factor
  rw [Finset.prod_comm (s := univ) (t := univ) (f := fun j u =>
    ∏ v with u < v, χ (-running g j u) (g v j))]
  apply prod_congr rfl
  intro u _
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro v _
  rw [← map_sum χ hz ha (g u), suffix g hg]

omit [Fintype I] [LinearOrder I] in
/-- Once a local letter is fixed, the new degree vector is a bijective
function of the old one, even if only some transitions are present. -/
theorem matching (x : I → Γ) : Function.Bijective (fun p : I → Γ => p + x) :=
  (Equiv.addRight x).bijective

end TriplePrice.Interleave
