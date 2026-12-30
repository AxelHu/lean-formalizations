import Posterior

/-!
A list at side information t may depend on all fresh randomness.
The comparison law q is normalized before any deletion. The mass
in each occupied cell is allowed to be a subprobability, and may
vanish entirely on a failed cutoff.
-/

noncomputable section
namespace FlagRecovery.Energy
open Set Real MeasureTheory Filter
open FlagRecovery.Posterior

theorem list_square {Y : Type*} (l : Finset Y) (m : Y → ℝ)
    {N E : ℝ} (size : (l.card : ℝ) ≤ N)
    (energy : ∑ y ∈ l, m y ^ 2 ≤ E) :
    (∑ y ∈ l, m y) ^ 2 ≤ N * E := by
  have nn : 0 ≤ N := le_trans (by positivity) size
  have cs := Finset.sum_mul_sq_le_sq_mul_sq l (fun _ => (1 : ℝ)) m
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul size energy (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) nn)

variable {T R Y : Type*} [Fintype R] [MeasurableSpace T]
  {ν : Measure T} [IsProbabilityMeasure ν]

/-- A comparison bound directly in terms of the energy times list length.
There is no assumption that the marginal mass of an individual retained
fibre is bounded below, nor any division by such a mass. -/
theorem transfer_list (p q : T → R → ℝ) (E : R → Set T)
    (L : T → Finset Y) (m : T → Y → ℝ) (cost : T → ℝ) (u N : ℝ)
    (hp : ∀ t r, 0 ≤ p t r) (hq : ∀ t r, 0 ≤ q t r)
    (one : ∀ t, ∑ r, p t r = 1) (one' : ∀ t, ∑ r, q t r = 1)
    (ac : ∀ᵐ t ∂ν, ∀ r, 0 < p t r → 0 < q t r)
    (size : ∀ᵐ t ∂ν, ((L t).card : ℝ) ≤ N)
    (energy : ∀ᵐ t ∂ν, ∑ y ∈ L t, m t y ^ 2 ≤ cost t)
    (cover : ∀ᵐ t ∂ν, accepted q E t ≤ ∑ y ∈ L t, m t y)
    (int : Integrable (accepted p E) ν) (ik : Integrable (divergence p q) ν)
    (ic : Integrable cost ν) :
    2 * u * (∫ t, accepted p E t ∂ν) ≤
      2 * (∫ t, divergence p q t ∂ν) + 1 + exp (2*u) * N * (∫ t, cost t ∂ν) := by
  have unit : Integrable (fun _ : T => (1 : ℝ)) ν := integrable_const _
  have total : (∫ t, 2*u * accepted p E t ∂ν) ≤
      ∫ t, 2 * divergence p q t + 1 + exp (2*u) * N * cost t ∂ν := by
    refine integral_mono_ae (int.const_mul _) (((ik.const_mul _).add unit).add
      (ic.const_mul _)) ?_
    filter_upwards [ac, size, energy, cover] with t ha hs he hc
    have a := transfer (p := p) (q := q) E t (hp t) (hq t) ha (one t) (one' t) u
    have b := mul_le_mul_of_nonneg_left hc (exp_pos u).le
    have c := mul_le_mul_of_nonneg_left (list_square (L t) (m t) hs he)
      (sq_nonneg (exp u))
    have d := sq_nonneg (exp u * (∑ y ∈ L t, m t y) - 1)
    simp only [show 2*u = u+u from two_mul u, exp_add]
    nlinarith only [a, b, c, d]
  have comb : Integrable (fun t => 2 * divergence p q t + 1) ν :=
    (ik.const_mul _).add unit
  rw [integral_const_mul, integral_add comb (ic.const_mul _),
      integral_add (ik.const_mul _) unit, integral_const_mul, integral_const, probReal_univ,
      one_smul, integral_const_mul] at total
  exact total

end FlagRecovery.Energy
