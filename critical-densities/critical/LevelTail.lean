import TameScores
import HitProbability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Markov's inequality on all descendants, followed by summable upper tails.
No independence between the exceptional sets is used. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real Tree Filter MeasureTheory
open scoped ENNReal Topology

def high (K : Set Point) (f : Cost) (A : ℝ) (n : ℕ) (u : Path) :=
  {x | ∃ v : Path, v.length = n ∧ A ≤ f (u++v) ∧ x ∈ cyl K (u++v)}

variable {K : Set Point} {p t ε : ℝ} {f : Cost}

theorem high_split (K : Set Point) (f : Cost) (A : ℝ) (n : ℕ) (u : Path) :
    high K f A (n+1) u ⊆ high K f A n (u++[false]) ∪ high K f A n (u++[true]) := by
  rintro x ⟨v,e,hit,hx⟩
  cases v with
  | nil => simp at e
  | cons i v =>
    have a : x ∈ high K f A n (u++[i]) :=
      ⟨v,by simpa using e,by simpa using hit,by simpa using hx⟩
    cases i
    · exact Or.inl a
    · exact Or.inr a

theorem markov (k : Attractor K) (h : Range p) (a : 0 ≤ t)
    (f : Cost) (A : ℝ) (n : ℕ) (u : Path) :
    exp (t*A) * (source k h).real (high K f A n u) ≤
      mass p u * avg p (fun w => exp (t*f w)) n u := by
  induction n generalizing u with
  | zero =>
    by_cases hi : A ≤ f u
    · have sub : high K f A 0 u ⊆ cyl K u := by
        rintro x ⟨v,e,_,hx⟩
        simpa only [List.length_eq_zero_iff.mp e,List.append_nil] using hx
      have s := measureReal_mono (μ := source k h) sub
      rw [source_mass] at s
      rw [avg,mul_comm (mass p u)]
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi a)) s
        measureReal_nonneg (exp_pos _).le
    · have e : high K f A 0 u = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨v,l,t,_⟩
        apply hi
        simpa only [List.length_eq_zero_iff.mp l,List.append_nil] using t
      rw [e,measureReal_empty,mul_zero,avg]
      exact mul_nonneg (h.mass_pos u).le (exp_pos _).le
  | succ n ih =>
    have s := (measureReal_mono (μ := source k h) (high_split K f A n u)).trans
      (measureReal_union_le _ _)
    have b := mul_le_mul_of_nonneg_left s (exp_pos (t*A)).le
    have l := ih (u++[false])
    have r := ih (u++[true])
    simp only [mass_append,mass_one,weight,Bool.false_eq_true,↓reduceIte] at l r
    simp only [avg]
    linarith only [l,r,b]

theorem tail_bound (k : Attractor K) (h : Range p) (d : Tame p f) (q : Tight p f)
    (a : 0 ≤ t) (b : t ≤ 1/28) (ε : ℝ) (n : ℕ) :
    (source k h).real (high K f (n*ε) n []) ≤
      exp (2*t) * exp (392*t^2-t*ε)^n := by
  have s := markov k h a f (n*ε) n []
  rw [mass_nil,one_mul] at s
  apply le_of_mul_le_mul_left _ (exp_pos (t*(n*ε)))
  apply (s.trans (d.laplace h a b n [])).trans
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (q n)).2 a]

theorem high_rare (k : Attractor K) (h : Range p) (d : Tame p f) (q : Tight p f)
    (e : 0 < ε) : ∀ᵐ x ∂source k h, ∀ᶠ n : ℕ in atTop, x ∉ high K f (n*ε) n [] := by
  let t := min (ε/784) (1/28)
  have tp : 0 < t := by unfold t; positivity
  have lim : t ≤ ε/784 := min_le_left _ _
  have small : 392*t^2-t*ε < 0 := by
    linarith only [mul_pos tp (by linarith : 0 < ε-392*t)]
  have r := exp_lt_one_iff.mpr small
  have m := (summable_geometric_of_lt_one (exp_pos _).le r).mul_left (exp (2*t))
  apply ae_eventually_notMem
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' n : ℕ,
    exp (2*t) * exp (392*t^2-t*ε)^n)))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) m]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← ofReal_measureReal (μ := source k h)]
  exact ENNReal.ofReal_le_ofReal (tail_bound k h d q tp.le (min_le_right _ _) ε n)

end Critical.Cantor.Walk
