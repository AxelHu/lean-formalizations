import FJTail
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set
open scoped ContDiff
namespace FlatJets.Propagation

variable {f : ℝ → ℝ} {L C h : ℝ} {M : ℕ → ℝ} {V : Set ℝ}

def ratio (M : ℕ → ℝ) (j : ℕ) : ℝ := M (j+1) / M j

def profile (f : ℝ → ℝ) (C h : ℝ) (M : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv j f t / (C * (2*h)^j * M j)

lemma chain_of_derivative_bounds (hv : IsOpen V) (hi : Icc 0 L ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (hc : 0 < C) (hh : 0 < h)
    (hp : ∀ j, 0 < M j) (hm : Monotone (ratio M))
    (hb : ∀ j, ∀ t ∈ Icc 0 L, |iteratedDeriv j f t| ≤ C * h^j * M j) :
    Chain (profile f C h M) (fun j => h * ratio M j) L := by
  have hd (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j f) V := by
    induction j with
    | zero => rwa [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen hv (by simp)
  refine ⟨?_, fun _ _ hle => mul_le_mul_of_nonneg_left (hm hle) hh.le, ?_, ?_⟩
  · intro j
    exact mul_pos hh (div_pos (hp _) (hp _))
  · intro j t ht
    have hj := hp j
    unfold profile
    rw [abs_div, abs_of_pos (by positivity : 0 < C * (2*h)^j * M j)]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (hb j t ht).trans
    rw [div_pow, one_pow, mul_pow]
    exact le_of_eq (by field_simp)
  · intro j t ht
    have hj := hp j
    have hk := hp (j+1)
    have hx := ((hd j).contDiffAt (hv.mem_nhds (hi ht))).differentiableAt (by simp)
    convert hx.hasDerivAt.div_const (C * (2*h)^j * M j) using 1
    unfold profile ratio
    rw [iteratedDeriv_succ, pow_succ]
    field_simp

/-- A direct bound for an actual smooth scalar function on an open
    neighbourhood of the segment. The tail starts with M n / M (n+1). -/
theorem decay (hv : IsOpen V) (hi : Icc 0 L ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (hc : 0 < C) (hh : 0 < h)
    (hp : ∀ j, 0 < M j) (h0 : M 0 = 1) (hm : Monotone (ratio M))
    (hb : ∀ j, ∀ t ∈ Icc 0 L, |iteratedDeriv j f t| ≤ C * h^j * M j)
    (hz : ∀ j, iteratedDeriv j f 0 = 0) (hL : 0 ≤ L) (n : ℕ)
    (hs : Summable fun j => 1 / ratio M (n + j))
    (ht : 4*h*L < ∑' j, 1 / ratio M (n + j)) :
    |f L| ≤ C * (1/2 : ℝ)^n := by
  have hchain := chain_of_derivative_bounds hv hi hf hc hh hp hm hb
  have hzero (j) : profile f C h M j 0 = 0 := by simp [profile, hz]
  have he : (fun j => step (fun i => h * ratio M i) (n + j)) =
      (fun j => (1 / ratio M (n + j)) / (4*h)) := by
    funext j
    simp only [step, div_div]
    rw [← mul_assoc, mul_comm (4*h)]
  have ha : |profile f C h M 0 L| ≤ (1/2 : ℝ)^n := by
    apply hchain.flat_tail hzero hL n
    · rw [he]
      exact hs.div_const _
    · change L < ∑' j, (fun j => step (fun i => h * ratio M i) (n + j)) j
      rw [he, tsum_div_const, lt_div_iff₀ (by positivity)]
      simpa only [mul_comm L] using ht
  simpa only [profile, iteratedDeriv_zero, h0, pow_zero, one_mul, mul_one, abs_div, abs_of_pos hc,
    div_le_iff₀ hc, mul_comm C] using ha

end FlatJets.Propagation
