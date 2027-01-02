import WHPositive

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- At degree 2i it suffices to keep the first i quotients.
    This estimate also applies to approximate plateaux. -/
lemma lower_loss {i : ℕ} (hi : 0 < i) :
    w.L (2*i) * (w.R (2*i-1) * w.u i / (2*i:ℝ))^i ≤ w.M (2*i) := by
  have hk : 0 < (i:ℝ) := by exact_mod_cast hi
  have hu := w.positive i
  have hr := w.R_pos (2*i-1)
  have hm := (w.L_le (2*i) (show i ≤ 2*i by omega))
  rw [show 2*i-i=i by omega,Nat.cast_mul,Nat.cast_ofNat] at hm
  refine (mul_le_mul_of_nonneg_right hm (by positivity :
    0 ≤ (w.R (2*i-1) * w.u i / (2*i:ℝ))^i)).trans ?_
  rw [mul_assoc,← mul_pow,show 2*(i:ℝ) / w.R (2*i-1) *
      (w.R (2*i-1)*w.u i/(2*i:ℝ)) = w.u i by field_simp]
  have hs : w.M (2*i) = w.M i * ∏ j ∈ range i, w.u (i+j) := by
    rw [two_mul, M, prod_range_add]
    rfl
  rw [hs]
  apply mul_le_mul_of_nonneg_left _ (w.M_pos _).le
  have he : w.u i ^ i = ∏ _j ∈ range i, w.u i := by simp
  rw [he]
  exact prod_le_prod (fun _ _ => hu.le) fun j _ => w.mono (Nat.le_add_right i j)

lemma plateau {i r : ℕ} (hi : 0 < i) (hu : w.u (2*i-1+r) = w.u i) :
    w.L (2*i) * (((r:ℝ)+1)/(2*i:ℝ))^i ≤ w.M (2*i) := by
  have ht := w.R_count (2*i-1) r
  rw [hu, div_le_iff₀ (w.positive i)] at ht
  apply le_trans _ (w.lower_loss hi)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ht (by positivity)) _) (w.L_pos _).le

/-- A single majorant of the weight itself forces a uniform
    bound on the relative lengths of all constant-quotient runs. -/
theorem plateau_bound {h : ℝ} (hh : 0 < h) (hf : w.MajorizesJet w.M h) :
    ∃ D : ℝ, 0 < D ∧ ∀ i r : ℕ, 0 < i → w.u (2*i-1+r) = w.u i →
      ((r:ℝ)+1)/(2*i:ℝ) ≤ D := by
  obtain ⟨C,hC,hc⟩ := w.majorant_bound (fun i => (w.M_pos i).le) hh hf
  refine ⟨(1+C)*(16*h)^2,by positivity,?_⟩
  intro i r hi hu
  have h1 : C ≤ (1+C)^i :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right hC.le) hi.ne')
  have he := (w.plateau hi hu).trans (hc (2*i))
  rw [mul_comm (w.L _), mul_le_mul_iff_left₀ (w.L_pos _), pow_mul] at he
  apply le_of_pow_le_pow_left₀ hi.ne' (by positivity)
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right h1 (by positivity))

end Weight

end MixedWhitney
