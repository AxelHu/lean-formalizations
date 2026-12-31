import WordComponents.PairWords
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat

/-! At a transcendental parameter or a rational with sufficiently large
reduced denominator, a point reading retains the polynomial on the graph. -/

noncomputable section
namespace WordComponents
open Polynomial
open scoped Polynomial

def Faithful (x : ℝ) : Prop :=
  ∀ p : ℤ[X], (∀ i, -10 ≤ p.coeff i ∧ p.coeff i ≤ 10) → val p x = 0 → p = 0

theorem large_den {p : ℤ[X]} {r : ℚ} (h : val p r = 0) (hn : p ≠ 0) :
    r.den ≤ p.leadingCoeff.natAbs := by
  have he : aeval r p = 0 := by
    apply (algebraMap ℚ ℝ).injective
    rw [← aeval_algebraMap_apply,map_zero]
    exact h
  rw [← Rat.isFractionRingDen]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hn))
    (Int.natAbs_dvd_natAbs.mpr (den_dvd_of_is_root he))

theorem faithful_rat (r : ℚ) (h : 10 < r.den) : Faithful r := by
  intro p hp he
  by_contra hn
  have hh := h.trans_le (large_den he hn)
  unfold leadingCoeff at hh
  have ht := hp p.natDegree
  omega

theorem faithful_trans {x : ℝ} (hx : ¬ IsAlgebraic ℚ x) : Faithful x := by
  intro p _ he
  by_contra hn
  have hne : p.map (algebraMap ℤ ℚ) ≠ 0 := fun h =>
    hn (map_injective _ (IsFractionRing.injective _ _) (h.trans (Polynomial.map_zero _).symm))
  exact hx ⟨_,hne,by rw [aeval_map_algebraMap]; exact he⟩

theorem Small.shift {p : ℤ[X]} (hp : Small p) (k : ℕ) : Small (X^k*p) := by
  intro i
  rw [coeff_X_pow_mul']
  split
  · exact hp _
  · norm_num

theorem height {p r : ℤ[X]} (hp : Small p) (hr : Small r) (i : ℕ) :
    -10 ≤ (p + Q*r).coeff i ∧ (p + Q*r).coeff i ≤ 10 := by
  have he : Q*r = r-X^1*r-X^2*r+X^3*r+X^3*r-X^4*r+X^5*r+X^6*r-X^7*r := by
    unfold Q
    ring
  rw [he]
  simp only [coeff_add,coeff_sub]
  have h₀ := hp i
  have h := hr i
  have h₁ := hr.shift 1 i
  have h₂ := hr.shift 2 i
  have h₃ := hr.shift 3 i
  have h₄ := hr.shift 4 i
  have h₅ := hr.shift 5 i
  have h₆ := hr.shift 6 i
  have h₇ := hr.shift 7 i
  omega

variable {n : ℕ} {x : ℝ} {u v : PairWord n}

theorem faithful_iff (hx : Faithful x) :
    readAt x (val Q x) u = readAt x (val Q x) v ↔ onQ u = onQ v := by
  rw [point_Q,point_Q]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  apply sub_eq_zero.mp
  apply hx
  · rw [show onQ u - onQ v =
        bitsPoly u.1 - bitsPoly v.1 + Q*(bitsPoly u.2 - bitsPoly v.2) by unfold onQ; ring]
    exact height (small_bits _ _) (small_bits _ _)
  · rw [val,map_sub]
    exact sub_eq_zero.mpr h

end WordComponents
