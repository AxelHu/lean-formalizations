module
public import TriplePrice.MomentStep

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] {w : Profile.Value K} {y ξ a z : K}
    {P : K[X]} {c t : ℝ} {p : ℕ}

def poly (z : K) (d n : ℕ) : K[X] :=
  ∏ i ∈ range n, (X^d - Polynomial.C (z^i))

theorem Bound.factors (h : Bound w ξ y c t P) (hy : (scalarLevel w).ok y 0)
    (hc : 0 ≤ c) (hξ : (scalarLevel w).ok (ξ-1) c) (N : ℕ) (d : ℕ → ℝ)
    (hd : ∀ i < N, d i ≤ c) (hz : ∀ i < N, (scalarLevel w).ok (y-z^i) (d i)) :
    Bound w ξ y c (t+∑ i ∈ range N, d i) (P * poly z 1 N) := by
  induction N with
  | zero => simpa [poly] using h
  | succ n ih =>
    have hi := ih (fun i hi => hd i (by omega)) (fun i hi => hz i (by omega))
    have e : poly z 1 (n+1) = poly z 1 n * (X - Polynomial.C (z^n)) := by
      rw [poly,poly,prod_range_succ,pow_one]
    rw [e,← mul_assoc,sum_range_succ,← add_assoc]
    exact hi.linear hy hc hξ (hd n (by omega)) (hz n (by omega))

theorem Bound.power (Q : K[X])
    (hQ : ∀ R : K[X], Bound w ξ y c 0 R → Bound w ξ y c 0 (R*Q))
    (h : Bound w ξ y c 0 P) (l : ℕ) :
    Bound w ξ y c 0 (P*Q^l) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [pow_succ,← mul_assoc]
    exact hQ _ ih

/-- A multiple-of-p shift acts diagonally, with no charge cost. -/
theorem passive (h : ξ^p = 1) (hn : ξ ≠ 1) (z y : K) (P : K[X]) (i n : ℕ) :
    read y (P * poly z p n) (moment ξ i) =
      newton z n (y^p) * read y P (moment ξ i) := by
  have hp : (fun n => moment ξ i (n+p)) = moment ξ i := funext (periodic h hn i)
  induction n with
  | zero => simp [poly,newton]
  | succ n ih =>
    have hu : poly z p (n+1) = poly z p n * (X^p-Polynomial.C (z^n)) := prod_range_succ _ _
    rw [hu, ← mul_assoc, step, hp, ih]
    unfold newton
    rw [prod_range_succ]
    ring

theorem Bound.stride (h : Bound w ξ y c 0 P) (hp : ξ^p = 1) (hn : ξ ≠ 1)
    (n : ℕ) (ha : a ≠ 0) (he : (scalarLevel w).ok (newton z n (y^p)) (w.v a)) :
    Bound w ξ y c 0 (P * (poly z p n * Polynomial.C a⁻¹)) := by
  rw [← mul_assoc]
  apply Bound.normalize (t := w.v a) _ ha rfl
  intro i
  rw [passive hp hn]
  exact (scalarLevel w).times he (h i) (by linarith)

end TriplePrice.Charged.Moments
