module
public import TriplePrice.HalfAllocation

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

/-- At equal gaps the scalar kink persists for four exponents, even
though the price coincidence continues for all e at least four. -/
theorem binary_half_iff (he : 2 ≤ e) (hβ : 0 < β) (ha : 0 < a) :
    Best 2 e 1 β a a (1/4) ↔ 4 ≤ e ∧ e ≤ 7 := by
  have h₀ : 0 < e := by omega
  have hp : 2 ≤ 2 := by decide
  have hk : B 2/2 = 1/4 := by norm_num [B,A]
  rw [← hk]
  have heq := half_best hp he hβ ha
  have hx : A 2-B 2/2 = 3/4 := by norm_num [A,B]
  rw [hx,hk] at heq
  constructor
  · intro h
    have h₁ := before_boundary hp he hβ ha h
    refine ⟨h₁,?_⟩
    by_contra! hg
    have hv := upper_clip hp h₀ 2 (3/4)
    rw [hk] at h
    rw [heq.mp h] at hv
    have hu : (8 : ℝ) ≤ ((e : ℕ):ℝ) := by exact_mod_cast (show 8 ≤ e by omega)
    have h₂ : 3 < e := by omega
    norm_num [cap,h₂,base,Nat.cast_sub (show 3 ≤ e by omega),A] at hv
    linarith
  rintro ⟨hl,hr⟩
  rw [hk,heq]
  have h₁ := upper_clip hp h₀ 1 (3/4)
  have h₂ := lower_clip hp h₀ 2 (3/4)
  have h₃ : 2 < e := by omega
  have h₄ : 3 ≤ e := by omega
  have hh : (4 : ℝ) ≤ e := by exact_mod_cast hl
  have hh' : (e:ℝ) ≤ 7 := by exact_mod_cast hr
  norm_num [cap,base,h₃,Nat.cast_sub h₄,Nat.cast_sub he,A] at h₁ h₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> linarith

end TriplePrice.Charged.Bands
