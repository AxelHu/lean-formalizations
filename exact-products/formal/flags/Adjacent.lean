import Margin

/-!
The single-frequency argument for adjacent projected dimensions.
No positive lower bound on the current dimension κ is needed.
-/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Function
open FlagRecovery.Posterior

theorem one_paid {M ξ κ N s a e c : ℝ}
    (sp : 0 ≤ s) (ap : 0 ≤ a) (ep : 0 ≤ e) (cp : 0 ≤ c)
    (list : N ≤ exp ((κ+ξ)*M))
    (band : s ≤ exp ((-κ-4*ξ)*M))
    (mass : a ≤ exp ((-κ+ξ)*M))
    (tube : e ≤ exp (-5*ξ*M))
    (osc : c ≤ exp (-5*ξ*M)) :
    exp (2*(ξ*M)) * N * (192 * (2*s*1 + (e+c)*a)) ≤ 768 * exp (-(ξ*M)) := by
  have hn := mul_le_mul_of_nonneg_left list (exp_pos (2*(ξ*M))).le
  have low : exp (2*(ξ*M)) * N * s ≤ exp (-(ξ*M)) := by
    refine (mul_le_mul hn band sp (by positivity)).trans_eq ?_
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have high (v : ℝ) (vp : 0 ≤ v) (hv : v ≤ exp (-5*ξ*M)) :
      exp (2*(ξ*M)) * N * (v*a) ≤ exp (-(ξ*M)) := by
    refine (mul_le_mul hn (mul_le_mul hv mass ap (exp_pos _).le)
      (mul_nonneg vp ap) (by positivity)).trans_eq ?_
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  linarith only [low, high e ep tube, high c cp osc]

variable {S Q T I J : Type*} [MeasurableSpace S] [MeasurableSpace Q]
  [MeasurableSpace T] [Fintype J] {μ : Measure S} {ν : Measure Q} {ρ : Measure T}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ρ]

/-- The bound uses only intervals of length one in scaled coordinates.
The arbitrary lists depend on the fresh flag. The bound out of the
low band is required only for horizontal frequencies. -/
theorem one_frequency {X : S → ℝ} {P : T → Q → ℝ}
    (hx : Measurable X) (hp : Measurable (uncurry P))
    {a s e c N M ξ κ : ℝ} (ap : 0 ≤ a) (sp : 0 ≤ s)
    (ep : 0 ≤ e) (cp : 0 ≤ c) (np : 0 ≤ N)
    (list : N ≤ exp ((κ+ξ)*M))
    (band : s ≤ exp ((-κ-4*ξ)*M))
    (mass : a ≤ exp ((-κ+ξ)*M))
    (tube : e ≤ exp (-5*ξ*M)) (osc : c ≤ exp (-5*ξ*M))
    (first : IntervalMass μ X a)
    (hm : μ.real univ ≤ 1) (hn : ν.real univ ≤ 1)
    {H : Set T} (mh : MeasurableSet H)
    (escape : ∀ u ∉ lowBand s, ∀ y : Q, ∃ B : Set Q,
      MeasurableSet B ∧ ν.real B ≤ e ∧ ∀ x ∉ B,
        kernel (ρ.restrict H) (fun t z => freq u * P t z) y x ≤ c)
    (L : T → Finset I) (C : T → I → Set (S × Q))
    (size : ∀ t, ((L t).card : ℝ) ≤ N) (cut : ∀ t ∉ H, L t = ∅)
    (meas : ∀ t ∈ H, ∀ i ∈ L t, MeasurableSet (C t i))
    (uniq : ∀ t ∈ H, ∀ i ∈ L t, ∀ j ∈ L t, ∀ x ∈ C t i, x ∈ C t j → i = j)
    (small : ∀ t ∈ H, ∀ i ∈ L t, ∀ x ∈ C t i, ∀ y ∈ C t i,
        |X x.1 + P t x.2 - (X y.1 + P t y.2)| ≤ 1)
    (p q : T → J → ℝ) (E : J → Set T)
    (pos : ∀ t j, 0 ≤ p t j) (nonneg : ∀ t j, 0 ≤ q t j)
    (one : ∀ t, ∑ j, p t j = 1) (one' : ∀ t, ∑ j, q t j = 1)
    (ac : ∀ᵐ t ∂ρ, ∀ j, 0 < p t j → 0 < q t j)
    (record : S × Q → J)
    (fibre : ∀ j, MeasurableSet {z | record z = j})
    (law : ∀ t j, t ∈ E j → q t j ≤ (μ.prod ν).real {z | record z = j})
    (cover : ∀ t z, t ∈ E (record z) → ∃ i ∈ L t, z ∈ C t i)
    (int : Integrable (accepted p E) ρ) (ik : Integrable (divergence p q) ρ) :
    2 * (ξ*M) * (∫ t, accepted p E t ∂ρ) ≤ 2 * (∫ t, divergence p q t ∂ρ)
        + 1 + 768 * exp (-(ξ*M)) := by
  let Y : S → ℝ := fun _ => 0
  let R : T → Q → ℝ := fun _ _ => 0
  have second : IntervalMass μ Y 1 := fun _ =>
    (measureReal_mono (subset_univ _)).trans hm
  have hr : Measurable (uncurry R) := measurable_const
  have esc : ∀ u ∉ lowBand s, ∀ v : Sample, ∀ y : Q, ∃ B : Set Q,
      MeasurableSet B ∧ ν.real B ≤ e ∧ ∀ x ∉ B,
        kernel (ρ.restrict H) (shiftedPhase P R u v) y x ≤ c := by
    intro u hu v y
    have heq : shiftedPhase P R u v = fun t z => freq u * P t z := by
      funext t z
      simp [shiftedPhase, phase, R]
    rw [heq]
    exact escape u hu y
  have grid (t : T) (ht : t ∈ H) : Rectangles (fun z => X z.1 + P t z.2)
      (fun z => Y z.1 + R t z.2) (L t) (C t) := by
    refine ⟨meas t ht, uniq t ht, ?_⟩
    intro i hi x hx' y hy'
    exact ⟨small t ht i hi x hx' y hy', by simp [Y, R]⟩
  have h := two_scale_list hx (measurable_const : Measurable Y) hp hr
    ap zero_le_one sp ep cp np first second hm hn mh esc L C size cut grid p q E (ξ*M)
    pos nonneg one one' ac record fibre law cover int ik
  exact h.trans (add_le_add le_rfl (one_paid sp ap ep cp list band mass tube osc))

end FlagRecovery.Energy
