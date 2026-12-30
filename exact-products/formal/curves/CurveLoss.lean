import CurveBoxes

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


/-! A direct geometric-decay conclusion with room for enlargement,
chart multiplicity and a growing mass ratio. -/

def depth (n : ℕ) : ℕ := 8*n+12

theorem scales (n : ℕ) : 2 ≤ (2:ℝ)^(depth n+1)*(1/2^depth n) := by
  rw [pow_succ]
  apply le_of_eq
  field_simp

theorem decay (n : ℕ) :
    16 * (4*(1/(2:ℝ)^depth n)+8*↑(depth n+1)*(1/2^depth n)) *
      2^(4*n) ≤ (1/2^n)^2 := by
  have a : 1728+1024*(n:ℝ) ≤ 4096*(4:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  have e : (2:ℝ)^depth n = 4096 * 4^n * (2^n)^2 * 2^(4*n) := by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul,
      show (4096:ℝ)=2^12 by norm_num,← pow_add,← pow_add,← pow_add]
    congr 1
    unfold depth
    omega
  rw [e]
  unfold depth
  push_cast
  field_simp
  linarith

variable {Ω I V ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {F : ι → Type*} [∀ i, Fintype (F i)]

theorem curve_hit (n : ℕ) (C : ∀ i, Box Ω I (F i) V) {M : ℝ} {N : ℕ}
    (p : 0 ≤ M) (h : ∀ i, (C i).paid M N)
    (u : ∀ i, (C i).cost ≤ 1/2^depth n)
    (b : Summable fun i => (C i).input) (c : Summable fun i => (C i).output)
    (loss : (N:ℝ)*M*(∑' i, (C i).input)*(∑' i, (C i).output) ≤ 2^(4*n)) :
    (Summable fun i => (C i).hits) ∧ (∑' i, (C i).hits) ≤ 1/2^n := by
  obtain ⟨s,e⟩ := boxes C p h (by positivity) u (depth n+1) (scales n) b c
  refine ⟨s,le_of_sq_le_sq (e.trans ?_) (by positivity)⟩
  refine le_trans ?_ (decay n)
  have a : 0 ≤ 16 * (4*(1/(2:ℝ)^depth n)+8*↑(depth n+1)*(1/2^depth n)) := by
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left loss a)
  exact le_of_eq (by ring)

end FlagRecovery.Curve
