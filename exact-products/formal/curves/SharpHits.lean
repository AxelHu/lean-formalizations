import CurveSquare
import LogClock
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The loss is one factor of the number of dyadic scales in the
square of the incidence, with no dependence on the dimension or the
size of the second velocity. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


theorem sum_squares {ι : Type*} {a b c : ι → ℝ} {C : ℝ} (pC : 0 ≤ C)
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i) (pc : ∀ i, 0 ≤ c i)
    (hb : Summable b) (hc : Summable c)
    (price : ∀ i, a i ^ 2 ≤ C * b i * c i) :
    Summable a ∧ (∑' i, a i)^2 ≤ C * (∑' i, b i) * ∑' i, c i := by
  have h (t : ℝ) (i : ι) : 2*t*a i ≤ t^2*b i + C*c i := by
    rcases (pb i).eq_or_lt with eq | lt
    · rw [← eq,mul_zero,zero_add]
      have e := price i
      rw [← eq,mul_zero,zero_mul] at e
      rw [show a i = 0 by nlinarith,mul_zero]
      exact mul_nonneg pC (pc i)
    apply le_of_mul_le_mul_left _ lt
    nlinarith only [sq_nonneg (a i - t*b i),price i]
  have ha : Summable a := by
    refine Summable.of_nonneg_of_le pa ?_ (hb.add (hc.mul_left C))
    intro i
    dsimp
    linarith [h 1 i,pa i]
  refine ⟨ha,?_⟩
  have v (t : ℝ) : 2*t*(∑' i, a i) ≤ t^2*(∑' i, b i) + C * ∑' i, c i := by
    have z := (ha.mul_left (2*t)).tsum_le_tsum (h t)
      ((hb.mul_left (t^2)).add (hc.mul_left C))
    rw [(ha.hasSum.mul_left (2*t)).tsum_eq,
       ((hb.hasSum.mul_left (t^2)).add (hc.hasSum.mul_left C)).tsum_eq] at z
    exact z
  rcases (tsum_nonneg pb).eq_or_lt with eq | lt
  · have hz : a = fun _ => 0 := by
      ext i
      have ub : b i ≤ ∑' j, b j := hb.le_tsum i (fun _ _ => pb _)
      have z := price i
      rw [show b i = 0 by linarith [pb i],mul_zero,zero_mul] at z
      nlinarith
    rw [hz,← eq]
    simp
  have z := v ((∑' i, a i)/(∑' i, b i))
  field_simp at z
  linarith

variable {Ω I J V : Type*} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set (Ω × ℝ)}
    {a b : V} {K N : ℕ} {R w M : ℝ} {L : Set V}

theorem sharp_hits
    (loc : Ω → V) (code : Ω → I) (ref : J → V) (mass : J → ℝ)
    (h : MeasurableSet E) (hl : MeasurableSet L)
    (pos : ∀ j, 0 ≤ mass j) (hp : 0 ≤ M) (hw : 0 ≤ w)
    {r : ℝ} (hr : 0 < r) (n : ℕ) (big : 2 ≤ 2^n*r)
    (sparse : Sparse L a K w ∨ Sparse L b K w)
    (packing : ∀ z : V, ∃ f : Finset I, f.card ≤ N ∧
      ∀ x, dist (loc x) z ≤ R → code x ∈ f)
    (listed : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∀ z, dist (loc x + travel a b s) z ≤ R → z ∈ L)
    (bill : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∃ j, dist (loc x + travel a b s) (ref j) ≤ R ∧
        μ.real {y | code y = code x} ≤ M * mass j) :
    (radial μ E)^2 ≤
      16 * (4*r+8*n*(K*(2*w)))*N*M*μ.real univ * ∑ j, mass j := by
  have H := geometric_charge loc code ref mass hl pos hp packing listed bill
  have e := H.square μ h hr (by positivity : 0 ≤ (K:ℝ)*(2*w))
    (fun j => sheet_thin a b (ref j) hl hw sparse) n big
  have p : 0 ≤ radial μ E := integral_nonneg (fun _ => measureReal_nonneg)
  refine (pow_le_pow_left₀ p (radial_bound μ h) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left e (by norm_num : 0 ≤ (4:ℝ)^2)).trans_eq (by ring)

end FlagRecovery.Curve
