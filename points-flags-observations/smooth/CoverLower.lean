import FiniteCover

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {η : Measure X} {μ : Measure Ω} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]

/-- The cover and the exceptional sets are allowed to depend on the
chosen map. Only the numerical bound is required to be jointly measurable. -/
theorem cover_lower {p : ℕ → X → ℝ} {B : ℕ → X → Set X}
    (C : ℕ → FiniteCover X)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂η, ∀ᶠ m in atTop,
      (C m).Covers x (B m x) (Real.exp (-p m x - ε*m))) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂η, ∀ᶠ m in atTop, Real.exp (-p m x - ε*m) ≤ η.real (B m x) := by
  have he' : 0 < ε/2 := by positivity
  have hs : ∀ᵐ x ∂η, ∀ᶠ m in atTop,
      x ∉ (C m).exceptional η (Real.exp (-(ε/2) * m)) :=
    ae_small he' (Eventually.of_forall fun m => (C m).exceptional_le (Real.exp_pos _).le)
  filter_upwards [h _ he',hs] with x hx hx'
  filter_upwards [hx,hx'] with m hm hm'
  refine le_trans ?_ ((C m).mass_ge (Real.exp_pos _).le hm hm')
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem ae_reverse {p : Ω → X → Prop}
    (hp : MeasurableSet {z : Ω × X | p z.1 z.2})
    (h : ∀ᵐ w ∂μ, ∀ᵐ x ∂η, p w x) : ∀ᵐ x ∂η, ∀ᵐ w ∂μ, p w x := by
  have h₁ : ∀ᵐ z ∂μ.prod η, p z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (p := fun z => p z.1 z.2) hp).mpr h
  have h₂ : ∀ᵐ z ∂η.prod μ, p z.2 z.1 :=
    (Measure.measurePreserving_swap (μ := η) (ν := μ)).quasiMeasurePreserving.ae h₁
  exact Measure.ae_ae_of_ae_prod (p := fun z => p z.2 z.1) h₂

theorem cover_lower_swapped {p : ℕ → X → ℝ} {B : ℕ → Ω → X → Set X}
    (C : Ω → ℕ → FiniteCover X) (hp : ∀ m, Measurable (p m))
    (hm : ∀ m, Measurable (fun z : Ω × X => η.real (B m z.1 z.2)))
    (h : ∀ w, ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂η, ∀ᶠ m in atTop,
      (C w m).Covers x (B m w x) (Real.exp (-p m x - ε*m))) :
    ∀ᵐ x ∂η, ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      Real.exp (-p m x - ε*m) ≤ η.real (B m w x) := by
  let δ (k : ℕ) := 1 / (k + 1 : ℝ)
  have hs (k : ℕ) : ∀ᵐ x ∂η, ∀ᵐ w ∂μ, ∀ᶠ m in atTop,
      Real.exp (-p m x - δ k*m) ≤ η.real (B m w x) := by
    apply ae_reverse
    · let S (m : ℕ) := {z : Ω × X |
        Real.exp (-p m z.2 - δ k*m) ≤ η.real (B m z.1 z.2)}
      have hS (m : ℕ) : MeasurableSet (S m) := measurableSet_le
        (((((hp m).comp measurable_snd).neg).sub measurable_const).exp) (hm m)
      have heq : {z : Ω × X | ∀ᶠ m in atTop, z ∈ S m} = ⋃ n : ℕ, ⋂ m ≥ n, S m := by
        ext z
        simp [eventually_atTop]
      change MeasurableSet {z : Ω × X | ∀ᶠ m in atTop, z ∈ S m}
      rw [heq]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
        MeasurableSet.iInter fun _ => hS m
    exact Eventually.of_forall fun w => cover_lower (B := fun m => B m w) (C w) (h w)
      (by unfold δ; positivity)
  have h₀ := ae_all_iff.mpr hs
  filter_upwards [h₀] with x hx
  filter_upwards [ae_all_iff.mpr hx] with w hw ε he
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
  filter_upwards [hw k] with m h'
  exact le_trans (Real.exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg m)) _)) h'

end FlagRecovery.Smooth
