module
public import TriplePrice.CopiedGap

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

def tilt (p : ℕ) (β x : ℝ) :=
  (∑ i ∈ range p, Real.exp (-β*x*i) * (-β*i)) / digitSum p β x

/-- Strict lower affine support, proved without differentiability. -/
theorem strict_tilt (hp : 2 ≤ p) (hβ : 0 < β) (h : x ≠ y) :
    tilt p β x * (y-x) < digitLog p β y - digitLog p β x := by
  let a := digitLog p β x
  let b := digitLog p β y
  let w (i : ℕ) := Real.exp (-β*x*i)
  let u (i : ℕ) := -β*i*(y-x) + (a-b)
  have hex : ∃ i ∈ range p, u i ≠ 0 := by
    by_contra! h₀
    have h₁ := h₀ 0 (mem_range.mpr (by omega))
    have h₂ := h₀ 1 (mem_range.mpr (by omega))
    simp only [u,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,zero_mul,zero_add] at h₁ h₂
    rw [h₁,add_zero] at h₂
    exact (mul_ne_zero (neg_ne_zero.mpr hβ.ne') (sub_ne_zero.mpr h.symm)) h₂
  have he : ∑ i ∈ range p, w i * Real.exp (u i) = digitSum p β x := by
    calc
      _ = ∑ i ∈ range p, Real.exp (-β*y*i) * Real.exp (a-b) := by
        apply sum_congr rfl
        intro i _
        unfold w u
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [← sum_mul,← digitSum_eq,Real.exp_sub]
        unfold a b digitLog
        rw [Real.exp_log (digitSum_pos hp ..),Real.exp_log (digitSum_pos hp ..),
          mul_div_cancel₀ _ (digitSum_pos hp ..).ne']
  have hlt : ∑ i ∈ range p, w i * (u i+1) < digitSum p β x := by
    apply lt_of_lt_of_eq _ he
    apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
    obtain ⟨i,hi,hne⟩ := hex
    exact ⟨i,hi,mul_lt_mul_of_pos_left (Real.add_one_lt_exp hne) (Real.exp_pos _)⟩
  have hsum : (∑ i ∈ range p, w i * (u i+1)) =
      (∑ i ∈ range p, w i * (-β*i)) * (y-x) + digitSum p β x * (a-b+1) := by
    rw [digitSum_eq,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold u w
    ring
  rw [hsum] at hlt
  unfold tilt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (digitSum_pos hp ..)]
  unfold w a b at hlt
  linarith only [hlt]

structure Supported (F D : ℝ → ℝ) : Prop where
  lower : ∀ {x y}, x ≠ y → D x*(y-x) < F y - F x

theorem Supported.increasing {F D : ℝ → ℝ} (s : Supported F D) : StrictMono D := by
  intro x y h
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr h)).mp
  linarith only [s.lower h.ne,s.lower h.ne']

theorem supports (hp : 2 ≤ p) (hβ : 0 < β) : Supported (digitLog p β) (tilt p β) :=
  ⟨strict_tilt hp hβ⟩

end TriplePrice.Charged.Bands
