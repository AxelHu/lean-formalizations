import CountableLine.Conditional
import CountableLine.Multiplicities

/-! A single vanishing error controls every discarded event of a
given word length, including events selected after other parameters.
All costs below are in bits. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

variable (c : WordCode p S N)

def deviation (n : ℕ) := ∫ x, |(c.size n x:ℝ)/n - c.mean| ∂p.μ

def waste := c.mean * Real.log (2*N) / Real.log 2

def overhead (n : ℕ) := (c.cap n / n + Real.log (2*N) * deviation c n) / Real.log 2

omit [Countable A] [MeasurableSingletonClass A] in
theorem log_nn (u : 0 < N) : 0 ≤ Real.log ((2:ℝ)*N) := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast u
  exact Real.log_nonneg (by linarith)

omit [Countable A] [MeasurableSingletonClass A] in
theorem waste_nn (u : 0 < N) : 0 ≤ waste c :=
  div_nonneg (mul_nonneg c.mean_nn (log_nn u)) log_two_pos.le

theorem overhead_zero : Tendsto (overhead c) atTop (𝓝 0) := by
  simpa only [overhead,deviation,mul_zero,add_zero,zero_div] using
    (c.cap_limit.add (c.length_limit.const_mul (Real.log (2*N)))).div_const (Real.log 2)

theorem length_tail (n : ℕ) (B : Set (Path A)) :
    (∫ x in B, (c.size n x:ℝ) ∂p.μ) / n ≤ p.μ.real B * c.mean + deviation c n := by
  let g := fun x => (c.size n x:ℝ)/n
  have i : Integrable g p.μ := (c.length_integrable n).div_const _
  have j : Integrable (fun x => |g x - c.mean|) p.μ := (i.sub (integrable_const _)).abs
  have le (x) : g x ≤ c.mean + |g x - c.mean| := by linarith only [le_abs_self (g x - c.mean)]
  rw [←integral_div]
  apply (integral_mono i.restrict ((integrable_const c.mean).add j.restrict) le).trans
  rw [integral_add' (integrable_const _) j.restrict,setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (setIntegral_le_integral j (Eventually.of_forall fun _ => abs_nonneg _))

theorem discarded (u : 0 < N) (n : ℕ) {B : Set (Path A)} (m : MeasurableSet B) :
    p.μ.real B * H (ProbabilityTheory.cond p.μ B) (reading A n) / n ≤
      p.μ.real B * waste c + overhead c n := by
  have h := div_le_div_of_nonneg_right (c.event_cost u n m) (Nat.cast_nonneg n)
  rw [mul_div_right_comm,add_div,mul_div_assoc (Real.log (2*N))] at h
  have t := mul_le_mul_of_nonneg_left (length_tail c n B) (log_nn u)
  have j := h.trans (add_le_add le_rfl t)
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  unfold waste overhead
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [j]

theorem discard_uniform (d : IntegrableWords p S) :
    ∃ (C : ℝ) (e : ℕ → ℝ), 0 ≤ C ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ (n : ℕ) {B : Set (Path A)}, MeasurableSet B →
        p.μ.real B * H (ProbabilityTheory.cond p.μ B) (reading A n) / n ≤
          p.μ.real B * C + e n := by
  obtain ⟨N,u,⟨c⟩⟩ := d.raw
  exact ⟨waste c, overhead c,waste_nn c u,overhead_zero c,fun n _ m => discarded c u n m⟩

end CutOverlaps.History.Junction.Ledger
end
