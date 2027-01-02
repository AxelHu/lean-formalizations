import WHRoofAvg
import WHTransfer

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real
namespace Selection

theorem allowance_smaller {A : ℕ → Weight} {r : ℕ → ℕ} {t c : ℕ → ℝ}
    (h : Allowance A r t c) (hA : Nested A)
    {C : ℝ} (hC : ∀ n, avg h.roof.F 2 n ≤ C) (m : ℕ) :
    Smaller (h.roof.toWeight hC).M (A m).M := by
  intro b hb
  obtain ⟨n,hn⟩ := exists_nat_gt (1/b)
  let l := max m n
  have hl := scale_pos l
  have hlt : 1 / scale l < b := by
    rw [div_lt_iff₀ hl, mul_comm, ← div_lt_iff₀ hb]
    have hnm : (n:ℝ) ≤ l := by exact_mod_cast le_max_right m n
    unfold scale
    linarith
  apply geometric_absorb (one_div_pos.mpr hl) hlt (C := exp (c l))
    (fun k => ((A m).M_pos k).le)
  intro k
  apply (h.roof.toWeight_le hC hl (h.major l) k).trans
  exact mul_le_mul_of_nonneg_left (hA m l (le_max_left _ _) k) (by positivity)

def site (A : ℕ → Weight) (r : ℕ → ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 2 else (A (r k)).test k / scale (r k)

lemma site_pos (A : ℕ → Weight) (r : ℕ → ℕ) (k : ℕ) : 0 < site A r k := by
  rcases k.eq_zero_or_pos with h|h
  · simp [site,h]
  rw [site, if_neg h.ne']
  exact div_pos ((A _).test_pos h) (scale_pos _)

/-- Countable, termwise nested targets with arbitrary crossing of quotients.
    A single nonquasianalytic weight U is strictly smaller than every target,
    and controls the given profile at one fixed exponential scale. -/
theorem select_weight (A : ℕ → Weight) (hA : Nested A) {p : ℕ → ℝ}
    (hp : ∀ l, Smaller p (A l).L) :
    ∃ U : Weight, (∀ l, Smaller U.M (A l).M) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k, p k ≤ C * (2 * exp 2)^k * U.L k := by
  obtain ⟨r,hr,hp'⟩ := choose_index A hp
  obtain ⟨c,h⟩ := penalties A hr (site_pos A r)
  have h0 := h.roof_avg hA (site_pos A r 0)
  have hz : site A r 0 = 2 := by simp [site]
  simp only [hz] at h0
  let U := h.roof.toWeight h0
  refine ⟨U,allowance_smaller h hA h0,?_⟩
  apply full_bound (c := exp 1) U.L_pos (by positivity) (by positivity)
  filter_upwards [hp',eventually_gt_atTop (0:ℕ)] with k hk hk0
  have hcost := h.roof.toWeight_cost h0 (site_pos A r k)
    (h.roof_avg hA (site_pos A r k))
  rw [site, if_neg hk0.ne', mul_div_cancel₀ _ (scale_pos (r k)).ne'] at hcost
  exact hk.trans (transfer U (A (r k)) hk0 (scale_pos (r k)) hcost)

end Selection

end MixedWhitney
