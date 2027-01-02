import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Finset Filter Topology
namespace JetBases

/-- The sites are x, x², x⁴, ... together with the origin. -/
structure Sites where
  r : ℕ → ℝ
  pos (j : ℕ) : 0 < r j
  small (j : ℕ) : r j ≤ 1/6
  next (j : ℕ) : r (j+1) = r j ^ 2

variable (X : Sites)

theorem Sites.ltOne (j : ℕ) : X.r j < 1 := lt_of_le_of_lt (X.small j) (by norm_num)

theorem Sites.anti : StrictAnti X.r := by
  apply strictAnti_nat_of_succ_lt
  intro j
  rw [X.next]
  rw [sq]
  exact mul_lt_of_lt_one_right (X.pos j) (X.ltOne j)

theorem Sites.zero : Tendsto X.r atTop (𝓝 0) := by
  have he : ∀ j, X.r j = X.r 0 ^ (2^j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [X.next, ih, pow_succ (2:ℕ), pow_mul]
  rw [funext he]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (X.pos 0).le (X.ltOne 0)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))

/-- The entries are Taylor coefficients, normalized by factorials. -/
structure Jet where
  origin : ℕ → ℝ
  site : ℕ → ℕ → ℝ

def translateTerm (a : ℕ → ℝ) (t : ℝ) (k l : ℕ) :=
  (l.choose k : ℝ) * a l * t^(l-k)

def trunc (a : ℕ → ℝ) (t : ℝ) (s k : ℕ) :=
  ∑ l ∈ range s, translateTerm a t k l

/-- Taylor estimates against the origin through order m. At s = k
the polynomial is zero and the estimate bounds a component itself. -/
def BoundedAt (F : Jet) (m : ℕ) (M : ℝ) : Prop :=
  0 ≤ M ∧ (∀ k ≤ m, |F.origin k| ≤ M) ∧
  ∀ s ≤ m, ∀ k ≤ s, ∀ i,
    |F.site i k - trunc F.origin (X.r i) s k| ≤ M * X.r i ^ (s-k)

def Whitney (F : Jet) : Prop :=
  ∀ m, ∃ M, BoundedAt X F m M

lemma trunc_at_order (a : ℕ → ℝ) (t : ℝ) (k : ℕ) : trunc a t k k = 0 := by
  unfold trunc
  apply sum_eq_zero
  intro l h
  simp [translateTerm, Nat.choose_eq_zero_of_lt (mem_range.mp h)]

lemma BoundedAt.point {F : Jet} {m k : ℕ} {M : ℝ}
    (h : BoundedAt X F m M) (hk : k ≤ m) (i : ℕ) : |F.site i k| ≤ M := by
  simpa [trunc_at_order] using h.2.2 k hk k le_rfl i

lemma trunc_succ_zero (a : ℕ → ℝ) (t : ℝ) (s : ℕ) :
    trunc a t (s+1) 0 = trunc a t s 0 + a s * t^s := by
  simp [trunc, sum_range_succ, translateTerm]

/-- Matching just the isolated values forces the full jet at 0. -/
theorem origin_forced {F G : Jet} (hf : Whitney X F) (hg : Whitney X G)
    (he : ∀ i, F.site i 0 = G.site i 0) : F.origin = G.origin := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨M, hm⟩ := hf (n+1)
    obtain ⟨N, hn⟩ := hg (n+1)
    have hb (i : ℕ) : |F.origin n - G.origin n| ≤ (M+N) * X.r i := by
      have e : trunc F.origin (X.r i) n 0 = trunc G.origin (X.r i) n 0 := by
        apply sum_congr rfl
        intro k hk
        rw [translateTerm, translateTerm, ih k (mem_range.mp hk)]
      have h₁ := hm.2.2 (n+1) le_rfl 0 (Nat.zero_le _) i
      have h₂ := hn.2.2 (n+1) le_rfl 0 (Nat.zero_le _) i
      rw [trunc_succ_zero, e, he, Nat.sub_zero, pow_succ, abs_le] at h₁
      rw [trunc_succ_zero, Nat.sub_zero, pow_succ, abs_le] at h₂
      apply le_of_mul_le_mul_right _ (pow_pos (X.pos i) n)
      rw [← abs_of_pos (pow_pos (X.pos i) n), ← abs_mul, abs_le, abs_of_pos (pow_pos (X.pos i) n)]
      constructor <;> linarith
    have hlim : Tendsto (fun i => (M+N)*X.r i) atTop (𝓝 0) := by
      simpa using X.zero.const_mul (M+N)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
      tendsto_const_nhds hlim (Eventually.of_forall hb)))

end JetBases
