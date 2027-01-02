module
public import WeightBlocks.Alphabet

/-!
# Paying for the choice of a subset without a factor depending on N
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real

variable {q N : ℕ} {τ c h : ℝ}

theorem subsets_weight (L N : ℕ) {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    (subsets L N).card * x^N ≤ exp (L*x) := by
  let f (s : Finset (Fin L)) := x^s.card
  have hp : (subsets L N).card * x^N ≤ ∑ s, f s := by
    have hh := sum_le_sum (s:=subsets L N) (f:=fun _ => x^N) (g:=f) fun s hs =>
      pow_le_pow_of_le_one hx.le hu (mem_filter.mp hs).2
    rw [sum_const,nsmul_eq_mul] at hh
    exact le_trans hh (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun s _ _ => pow_nonneg hx.le _))
  have he := prod_add_one (f:=fun _ : Fin L => x) univ
  simp only [prod_const,powerset_univ,card_univ,Fintype.card_fin] at he
  unfold f at hp
  rw [← he] at hp
  rw [exp_natCast_mul]
  exact hp.trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _)

theorem subsets_cost (N : ℕ) (hq : 0 < q) :
    (subsets (q*N) N).card ≤ exp (N*(1+log q)) := by
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := by linarith
  have hh := subsets_weight (q*N) N (inv_pos.mpr hq₀) (inv_le_one_of_one_le₀ hq₁)
  rw [Nat.cast_mul,mul_comm (q:ℝ), mul_assoc,mul_inv_cancel₀ hq₀.ne',mul_one,
    inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq₀ _)] at hh
  rw [mul_add,mul_one,exp_add,exp_natCast_mul,exp_log hq₀]
  exact hh

theorem pay_choices (hN : 0 < N) (hq : 0 < q) (hc : c+2*τ ≤ 1)
    (ht : 0 ≤ τ) (hh : 0 ≤ h) (hlarge : 2+log q ≤ τ*h) :
    2*(subsets (q*N) N).card * exp (-demand (q*N) ((c+2*τ)/q) τ h)
      ≤ exp (-(c*N*h)) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq
  have he : (2:ℝ) ≤ exp N := by linarith only [hn,add_one_le_exp (N:ℝ)]
  have hb := mul_le_mul he (subsets_cost N hq) (Nat.cast_nonneg _) (exp_pos _).le
  apply le_trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  rw [← exp_add, ← exp_add, exp_le_exp]
  have heq : demand (q*N) ((c+2*τ)/q) τ h = (c+2*τ)*(1-τ)*N*h := by
    rw [demand,Nat.cast_mul]
    field_simp
  rw [heq]
  have ha : c+τ ≤ (c+2*τ)*(1-τ) := by nlinarith only [mul_le_mul_of_nonneg_right hc ht]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg N) hh),
    mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg N)]

end
end WeightBlocks.Pool
