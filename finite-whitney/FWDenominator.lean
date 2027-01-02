import FWIterate

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real
variable {X : Type*} [MetricSpace X] [DecidableEq X] {A : Set X}

/-- A weakened form of the product condition. It drops both locality and
the size bound, and only needs the indicated deep scales. -/
def ProductTests (A : Set X) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, 2 ≤ p → ∃ t₀ : ℝ, 1 ≤ t₀ ∧
    ∀ t ≥ t₀, ∀ a ∈ A, ∃ S : Finset X, (∀ b ∈ S, b ∈ A) ∧
      ∏ b ∈ S, max (exp (-t)) (dist a b) ≤ exp (-(t * p)) ∧
      ∀ b ∈ S, exp (-(B * (t*p))) ≤ ∏ x ∈ S.erase b, dist x b

theorem choose_step {δ C : ℝ} (hd : 0 < δ) :
    ∃ p : ℕ, 2 ≤ p ∧ C ≤ (p:ℝ)^δ := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max 1 (max 1 C ^ δ⁻¹))
  have hp' : (1:ℝ) < p := (le_max_left _ _).trans_lt hp
  have hC : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨p,by exact_mod_cast hp',?_⟩
  have he := Real.rpow_le_rpow (Real.rpow_pos_of_pos hC δ⁻¹).le
    ((le_max_right _ _).trans hp.le) hd.le
  rw [← Real.rpow_mul hC.le, inv_mul_cancel₀ hd.ne', Real.rpow_one,
    max_le_iff] at he
  exact he.2

/-- A single constant works for all finite lists, with repetitions,
and all cardinalities. This is the denominator estimate before applying
univariate interpolation. -/
theorem denominator {g : ℝ} (hg : 1 < g)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ exp (-1)) (h : ProductTests A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type*) [Fintype ι] [Nonempty ι] (z : ι → X),
      (∀ i, z i ∈ A) → ∃ a ∈ A,
        exp (-(C * (Fintype.card ι : ℝ)^g)) < ∏ i, dist a (z i) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨p,hp,hp'⟩ := choose_step (C := 2*((B+1)+2))
    (show 0 < (g-1)/g from div_pos (by linarith) (by linarith))
  obtain ⟨t₀,ht₀,hs⟩ := h p hp
  have ht : 0 < t₀ := by linarith
  have hp₀ : (1:ℝ) < p := by exact_mod_cast hp
  have hc : CanStep A t₀ p (B+1) := by
    intro t ht' a ha
    obtain ⟨S,hS,hm,hr⟩ := hs t ht' a ha
    exact ⟨S,cluster_of_products (ht₀.trans ht')
      (le_mul_of_one_le_right (by linarith) hp₀.le) hB hd ha hS hm hr⟩
  refine ⟨(2*((B+1)+2)*t₀+1)^g,by positivity,?_⟩
  intro ι _ _ z hz
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact witness_product z hz hg hp₀ ht₀ (by linarith) hp' hc

end FiniteWhitney
