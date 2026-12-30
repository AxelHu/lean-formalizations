  loss : HasFiniteIntegral (fun x => -Real.log (S.ρ (x 0))) p.μ
  bound : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a, S.ρ a ≤ r
