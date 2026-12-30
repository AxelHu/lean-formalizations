open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Ledger

/- The identity rotation suffices. Its key still records the exact
multiplicity of each letter of the countable alphabet. -/
theorem scalar_price (n : ℕ) : FiniteCost p.μ (S.scaleLabel n) ∧
    H p.μ (S.scaleLabel n) ≤ H p.μ (xi (fun _ => (1 : RatioMark Unit)) n) := by
  let s : A → RatioMark Unit := fun _ => 1
  refine finer (xi_finite d.paid s n)
    (ae_of_all _ fun x => ae_of_all _ fun y e => ?_)
  have h : (chunk n y).Perm (chunk n x) :=
    ((key_iff (s := s) (w := chunk n y) (v := chunk n x)).mp e).1
  exact (S.scalar_iff (chunk n y) (chunk n x)).mpr (h.map S.ρ).prod_eq

theorem scalar_finite (n : ℕ) : FiniteCost p.μ (S.scaleLabel n) :=
  (d.scalar_price n).1

theorem scalar_limit : Tendsto (fun n : ℕ => S.scaleCost p n / n) atTop (𝓝 0) := by
  have l := (key_rate d.paid (fun _ => (1 : RatioMark Unit))).mul_const (Real.log 2)
  rw [zero_mul] at l
  refine squeeze_zero (fun n => div_nonneg
    (mul_nonneg (integral_nonneg fun _ => bits_nn p.μ (S.scaleLabel n) _)
      log_two_pos.le) (Nat.cast_nonneg _)) (fun n => ?_) l
  rw [Similarities.scaleCost,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (d.scalar_price n).2 (Nat.cast_nonneg _)) log_two_pos.le
