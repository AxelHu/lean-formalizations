import LogClock
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A cubic charge can be summed over all coarse cells. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


theorem linear_bill {a b d : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pd : 0 ≤ d)
    (price : a^3 ≤ b^2*d) (t : ℝ) (pt : 0 ≤ t) :
    3*t^2*a ≤ 2*t^3*b + d := by
  rcases pb.eq_or_lt with eq | lt
  · rw [← eq,zero_pow (by decide : 2 ≠ 0),zero_mul] at price
    have z : a = 0 := by
      by_contra ne
      exact (not_lt.mpr price) (pow_pos (lt_of_le_of_ne pa (Ne.symm ne)) _)
    rw [z,← eq,mul_zero,mul_zero,zero_add]
    exact pd
  apply le_of_mul_le_mul_left _ (pow_pos lt 2)
  linarith only [price,mul_nonneg (sq_nonneg (a-t*b))
    (add_nonneg pa (show 0 ≤ 2*t*b by positivity))]

theorem cube_from_linear {a b d : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ t → 3*t^2*a ≤ 2*t^3*b+d) :
    a^3 ≤ b^2*d := by
  rcases pb.eq_or_lt with eq | lt
  · have ha : a = 0 := by
      by_contra ne
      have ap := lt_of_le_of_ne pa (Ne.symm ne)
      have ht := h (d/a+1) (by positivity)
      have h1 : 1 ≤ d/a+1 := by linarith [div_nonneg pd pa]
      rw [← eq,mul_zero,zero_add] at ht
      have id : (d/a+1)*a = d+a := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right
        (show d/a+1 ≤ (d/a+1)^2 by nlinarith) pa]
    rw [ha,← eq]
    simp
  have ht := h (a/b) (by positivity)
  field_simp at ht
  linarith

theorem sum_cubes {ι : Type*} {a b c : ι → ℝ} {C : ℝ} (pC : 0 ≤ C)
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i) (pc : ∀ i, 0 ≤ c i)
    (hb : Summable b) (hc : Summable c)
    (price : ∀ i, a i ^ 3 ≤ C * b i ^ 2 * c i) :
    Summable a ∧ (∑' i, a i)^3 ≤ C * (∑' i, b i)^2 * ∑' i, c i := by
  have h (t : ℝ) (pt : 0 ≤ t) (i : ι) : 3*t^2*a i ≤ 2*t^3*b i + C*c i :=
    linear_bill (pa i) (pb i) (mul_nonneg pC (pc i))
      ((price i).trans_eq (by ring)) t pt
  have ha : Summable a := by
    refine Summable.of_nonneg_of_le pa ?_ ((hb.mul_left 2).add (hc.mul_left C))
    intro i
    dsimp
    linarith [h 1 (by norm_num) i,pa i]
  refine ⟨ha,?_⟩
  rw [mul_comm C,mul_assoc]
  apply cube_from_linear (tsum_nonneg pa) (tsum_nonneg pb)
    (mul_nonneg pC (tsum_nonneg pc))
  intro t pt
  have v := (ha.mul_left (3*t^2)).tsum_le_tsum (h t pt)
    ((hb.mul_left (2*t^3)).add (hc.mul_left C))
  have eq := ((hb.hasSum.mul_left (2*t^3)).add (hc.hasSum.mul_left C)).tsum_eq
  rw [(ha.hasSum.mul_left (3*t^2)).tsum_eq,eq] at v
  exact v

variable {Ω I J V : Type*} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set (Ω × ℝ)}
    {a b : V} {K N : ℕ} {R w M : ℝ} {L : Set V}

theorem radial_hits
    (loc : Ω → V) (code : Ω → I) (ref : J → V) (mass : J → ℝ)
    (h : MeasurableSet E) (hl : MeasurableSet L)
    (pos : ∀ j, 0 ≤ mass j) (hp : 0 ≤ M) (hw : 0 ≤ w)
    (sparse : Sparse L a K w ∨ Sparse L b K w)
    (packing : ∀ z : V, ∃ f : Finset I, f.card ≤ N ∧
      ∀ x, dist (loc x) z ≤ R → code x ∈ f)
    (listed : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∀ z, dist (loc x + travel a b s) z ≤ R → z ∈ L)
    (bill : ∀ x s, s ∈ time → (x,s) ∈ E →
      ∃ j, dist (loc x + travel a b s) (ref j) ≤ R ∧
        μ.real {y | code y = code x} ≤ M * mass j) :
    (radial μ E)^3 ≤ 12288 * N * M * K * w * μ.real univ ^ 2 * ∑ j, mass j := by
  have p : 0 ≤ radial μ E := integral_nonneg (fun _ => measureReal_nonneg)
  have e := curve_hits loc code ref mass h hl pos hp hw sparse packing listed bill
  refine (pow_le_pow_left₀ p (radial_bound μ h) 3).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left e (by norm_num : 0 ≤ (4:ℝ)^3)).trans_eq (by ring)

end FlagRecovery.Curve
