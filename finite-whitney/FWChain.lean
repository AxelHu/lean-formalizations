import FWReading

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real Polynomial

/-- This is the bounded-degree consequence of local analytic reading
used here. The parameters can be chosen anew at each multiplier. -/
def UniformLocalReading (A : Set ℝ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∃ (q : ℕ) (C t₀ : ℝ), 1 ≤ t₀ ∧
    ∀ t ≥ t₀, ∀ a ∈ A, ∃ (E : Set ℝ) (r d : ℝ),
      IsCompact E ∧ a ∈ E ∧ E ⊆ A ∧
      (∀ x ∈ E, ∀ y ∈ E, dist x y ≤ d) ∧
      d^q < exp (-(t*p)) ∧ exp (-t) ≤ r ∧ C*exp (-t) ≤ r ∧
      LocalPolynomialBound E a q (exp (-(t*p))) r C

theorem products_of_reading {A : Set ℝ}
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ exp (-1))
    (h : UniformLocalReading A) : ProductTests A := by
  refine ⟨1,zero_le_one,?_⟩
  intro p hp
  obtain ⟨q,C,t₀,h₀,hs⟩ := h p hp
  refine ⟨t₀,h₀,?_⟩
  intro t ht a ha
  obtain ⟨E,r,d,hc,ha',he,hd',hq,hr,hC,hrd⟩ := hs t ht a ha
  have he1 : ∀ x ∈ E, dist a x ≤ 1 := fun x hx =>
    (hd _ ha x (he hx)).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have ht₀ : 0 < t := zero_lt_one.trans_le (h₀.trans ht)
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨S,_,hS,_,hm,hl⟩ := sharp_threshold hc ha' (exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht₀ hp₀)))
    (exp_pos _) hr hC hd' hq (reads_of_polynomial he1 hrd)
  refine ⟨S,fun x hx => he (hS x hx),hm,?_⟩
  intro b hb
  rw [one_mul]
  have hh := (le_max_left _ _).trans (hl b hb)
  simpa only [dist_comm b] using hh

/-- From bounded-degree readings to a global inequality for all degrees.
There is no assumption here about the rate of growth of q with p. -/
theorem markov_of_reading {A : Set ℝ} (hc : IsCompact A) (hi : A.Infinite)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ exp (-1))
    (h : UniformLocalReading A) {g : ℝ} (hg : 1 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ P : ℝ[X], P.natDegree ≤ n → (∀ z ∈ A, |P.eval z| ≤ 1) →
      ∀ x ∈ A, |P.derivative.eval x| ≤ (n+1 : ℝ) * (exp (C*(n:ℝ)^g) * n) :=
  markov_growth hc hi hd (products_of_reading hd h) hg

end FiniteWhitney
