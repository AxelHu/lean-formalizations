import WordComponents.Filter
import Mathlib.Topology.Order.IntermediateValue

/-! The finite check applies to polynomials of every degree. The
geometric tail is included with its worst possible sign. -/

noncomputable section
namespace WordComponents
open Polynomial
open scoped Polynomial

variable {p : ℤ[X]}

theorem test_sound {n : ℕ} {s : Tail} {u v : ℤ} (h : test n s u v = true)
    (hv : 0 < v) (hp : Small p) (hq : Small (Q*p + carry s)) :
    (u:ℝ) + (v:ℝ)*val p (4/5) < 0 := by
  induction n generalizing s u v p with
  | zero =>
    have h₁ : u + 5*v ≤ -6321745058635 := of_decide_eq_true h
    have h₂ : (u:ℝ) + 5*(v:ℝ) ≤ -6321745058635 := by exact_mod_cast h₁
    have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
    nlinarith [val_bound hp]
  | succ n ih =>
    obtain ⟨ha,hq'⟩ := advance hq
    have ht := test_descend h (hp 0) ha
    have he := ih ht (by omega) hp.drop hq'
    push_cast at he
    rw [val_step]
    linarith

theorem forced_sign (h : p.coeff 0 = 1) (hp : Small p) (hq : Small (Q*p)) :
    val p (4/5) < 0 := by
  have hh : Small (Q*p + carry zero) := by simpa using hq
  have he := (advance hh).2
  rw [h] at he
  have ht := test_sound certificate (by decide) hp.drop he
  rw [val_step,h]
  push_cast at *
  linarith

theorem small_neg (hp : Small p) : Small (-p) := by
  intro i
  have he := hp i
  rw [coeff_neg]
  omega

theorem positive_start (h : p.coeff 0 = 1) (hp : Small p) (hq : Small (Q*p)) :
    ∃ x ∈ Set.Ioo (0:ℝ) (4/5), val p x = 0 := by
  have hs : 0 < val p 0 := by rw [val_step,h]; norm_num
  exact intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 4/5)
    (f := val p) p.continuous_aeval.continuousOn ⟨forced_sign h hp hq,hs⟩

theorem forced_root (hn : p ≠ 0) (hp : Small p) (hq : Small (Q*p)) :
    ∃ x ∈ Set.Ioo (0:ℝ) (4/5), val p x = 0 := by
  induction p using Polynomial.degree_lt_wf.induction with
  | h p ih =>
    have hc := hp 0
    rcases (show p.coeff 0 = 1 ∨ p.coeff 0 = -1 ∨ p.coeff 0 = 0 by omega) with h|h|h
    · exact positive_start h hp hq
    · obtain ⟨x,hx,he⟩ := positive_start (p := -p) (by simp [h])
        (small_neg hp) (by rw [mul_neg]; exact small_neg hq)
      exact ⟨x,hx,by simpa [val] using he⟩
    · have hd : p.divX ≠ 0 := by
        intro he
        exact hn (by simpa [h] using divX_eq_zero_iff.mp he)
      have hh := (advance (p := p) (s := zero) (by simpa using hq)).2
      have hz : push zero 0 = zero := by simp [zero,push]
      rw [h,hz,carry_zero,add_zero] at hh
      obtain ⟨x,hx,he⟩ := ih _ (degree_divX_lt hn) hd hp.drop hh
      exact ⟨x,hx,by rw [val_step,h,he]; simp⟩

end WordComponents
