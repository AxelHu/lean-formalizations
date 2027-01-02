import WHDyadic

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real

/-- A dyadic estimate for an arbitrary log-convex candidate u, before
    its nonquasianalyticity is known. -/
lemma finite_charge {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) (hm : Monotone u)
    {F : ℝ → ℝ} (hf : ∀ x, 0 < x → ∀ j : ℕ,
      j * log x - log (∏ i ∈ range j, u i) ≤ F x)
    {t B : ℝ} (ht : 0 < t) (hB : ∀ n, avg F (2*t) n ≤ B) (m : ℕ) :
    (∑ i ∈ range m, beta (t/u i)) ≤ B := by
  let G := fun x => ∑ i ∈ range m, beta (x/u i)
  have h0 (x : ℝ) (hx : 0 < x) :
      (∑ i ∈ range m, lp (x/u i)) ≤ F x := by
    obtain ⟨j,_,he⟩ := lp_prefix hu hm hx m
    exact he.trans_le (hf x hx j)
  have h (x : ℝ) (hx : 0 < x) : 2*G x - G (2*x) ≤ F (2*x) := by
    apply le_trans _ (h0 _ (by positivity))
    unfold G
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    exact (beta_jump (div_pos hx (hu i))).2
  have hstep (x : ℝ) (hx : 0 < x) : G (2*x) ≤ G x + m := by
    have he : (m:ℝ) = ∑ _i ∈ range m, (1:ℝ) := by simp
    unfold G
    rw [he, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    exact beta_doubling (div_pos hx (hu i))
  exact telescope_limit ht h hstep hB

theorem summable_of_avg {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) (hm : Monotone u)
    {F : ℝ → ℝ} (hf : ∀ x, 0 < x → ∀ j : ℕ,
      j * log x - log (∏ i ∈ range j, u i) ≤ F x)
    {B : ℝ} (hB : ∀ n, avg F 2 n ≤ B) : Summable fun i => 1 / u i := by
  have hb : ∀ n, avg F (2*1) n ≤ B := by simpa using hB
  have h1 := finite_charge hu hm hf (by norm_num : (0:ℝ)<1) hb
  have h0 := hu 0
  have hc : 0 < 1 + 1/u 0 := by positivity
  apply summable_of_sum_range_le (fun i => (one_div_pos.mpr (hu i)).le)
    (c := (1+1/u 0)*B)
  intro m
  apply le_trans _ (mul_le_mul_of_nonneg_left (h1 m) hc.le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := one_div_pos.mpr (hu i)
  rcases le_total (1/u i) 1 with h|h
  · rw [beta_small h]
    exact le_mul_of_one_le_left hi.le (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_mul_of_one_le_right hc.le ?_)
    · exact (one_div_le_one_div_of_le (hu 0) (hm (Nat.zero_le i))).trans
        (le_add_of_nonneg_left (by norm_num))
    · rw [beta_large h]
      exact le_add_of_nonneg_right (log_nonneg h)

namespace Weight
variable (w : Weight)

theorem K_le_of_avg {F : ℝ → ℝ}
    (hf : ∀ x, 0 < x → ∀ j : ℕ, j * log x - log (w.M j) ≤ F x)
    {t B : ℝ} (ht : 0 < t) (hB : ∀ n, avg F (2*t) n ≤ B) :
    w.K t ≤ B :=
  le_of_tendsto (w.beta_summable ht).tendsto_sum_tsum_nat
    (Eventually.of_forall (finite_charge w.positive w.mono hf ht hB))

end Weight

end MixedWhitney
