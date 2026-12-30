import HitMoments

/-! After the first hit, transfer the input mass to nearby reference
cells. No measurable choice of cells and no positive lower bound
for a cell mass are required. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set (Ω × ℝ)}
    {code : Ω → I} {mass : J → ℝ} {g : J → Screen} {M : ℝ} {N : ℕ}

structure Charge (μ : Measure Ω) (E : Set (Ω × ℝ)) (code : Ω → I)
    (mass : J → ℝ) (g : J → Screen) (M : ℝ) (N : ℕ) : Prop where
  nonneg : ∀ j, 0 ≤ mass j
  factor : 0 ≤ M
  reach : ∀ s ∈ time, ∃ f : J → Finset I,
    (∀ j, (f j).card ≤ N) ∧
    ∀ x, (x,s) ∈ E → ∃ j, code x ∈ f j ∧
      μ.real {y | code y = code x} ≤ M * mass j ∧
      ∀ t ∈ time, (x,t) ∈ E → (g j).f (t-s) (t^2-s^2) = 1

def both (E : Set (Ω × ℝ)) (s t : ℝ) : Set Ω :=
  {x | (x,s) ∈ E ∧ (x,t) ∈ E}

theorem Charge.joint (H : Charge μ E code mass g M N)
    {s t : ℝ} (hs : s ∈ time) (ht : t ∈ time) :
    μ.real (both E s t) ≤
      ∑ j, (N:ℝ) * (M*mass j) * (g j).f (t-s) (t^2-s^2) := by
  classical
  obtain ⟨f,n,cover⟩ := H.reach s hs
  let A := fun j => (f j).filter (fun i =>
    μ.real {x | code x = i} ≤ M * mass j * (g j).f (t-s) (t^2-s^2))
  let B := fun j => ⋃ i ∈ A j, {x | code x = i}
  have sub : both E s t ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨j,hj,b,c⟩ := cover x hx.1
    apply mem_iUnion.mpr
    refine ⟨j,mem_iUnion₂.mpr ⟨code x,Finset.mem_filter.mpr ⟨hj,?_⟩,rfl⟩⟩
    rw [c t ht hx.2,mul_one]
    exact b
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  apply Finset.sum_le_sum
  intro j _
  have sz : (A j).card ≤ N := (Finset.card_filter_le _ _).trans (n j)
  have p := mul_nonneg (mul_nonneg H.factor (H.nonneg j)) ((g j).pos (t-s) (t^2-s^2))
  calc
    _ ≤ ∑ i ∈ A j, μ.real {x | code x = i} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ A j, M * mass j * (g j).f (t-s) (t^2-s^2) :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc (N:ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) p

omit [IsFiniteMeasure μ] in
theorem twice_total (h : MeasurableSet E) (s t : ℝ) :
    (∫ x, twice E x (s,t) ∂μ) = μ.real (both E s t)*|t-s| := by
  have b : MeasurableSet (both E s t) :=
    (measurable_prodMk_right h).inter (measurable_prodMk_right h)
  exact integral_indicator_const |t-s| b

theorem Charge.upper (H : Charge μ E code mass g M N) (h : MeasurableSet E) :
    (∫ p, ∫ x, twice E x p ∂μ ∂times) ≤
      ∑ j, (N:ℝ) * (M*mass j) * ((1/2:ℝ)*(g j).area) := by
  let r := fun j => (N:ℝ) * (M*mass j)
  have p (j) : 0 ≤ r j :=
    mul_nonneg (by positivity) (mul_nonneg H.factor (H.nonneg j))
  let f := fun j => fun a : ℝ × ℝ => r j * weight (g j) a.1 a.2
  have i : ∀ j ∈ Finset.univ, Integrable (f j) times :=
    fun j _ => (weight_int (g j)).const_mul (r j)
  calc
    _ ≤ ∫ a, ∑ j, f j a ∂times := by
      apply integral_mono_ae (twice_int μ h).integral_prod_right (integrable_finset_sum _ i)
      have a : ∀ᵐ z ∂times, z ∈ time ×ˢ time := by
        apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact ⟨hs,ht⟩
      filter_upwards [a] with z hz
      rcases z with ⟨s,t⟩
      change (∫ x, twice E x (s,t) ∂μ) ≤ ∑ j, f j (s,t)
      rw [twice_total h]
      refine (mul_le_mul_of_nonneg_right (H.joint hz.1 hz.2) (abs_nonneg _)).trans_eq ?_
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f,r,weight]
      ring
    _ ≤ _ := by
      rw [integral_finset_sum _ i]
      apply Finset.sum_le_sum
      intro j _
      unfold f
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (p j)
      exact (integral_prod _ (weight_int (g j))).trans_le (weighted_chord _)

/-- A literal cubic bound for the mean hit time. Each reference cell
can use either family of slices, independently of the others. -/
theorem Charge.thin (H : Charge μ E code mass g M N) (h : MeasurableSet E)
    {u : ℝ} (hu : 0 ≤ u) (sparse : ∀ j, (g j).Thin u) :
    (length μ E)^3 ≤ 96 * (N:ℝ) * M * u * μ.real univ ^ 2 * ∑ j, mass j := by
  refine (lower μ h).trans ?_
  have b := mul_le_mul_of_nonneg_left (H.upper h) (by positivity : 0 ≤ 8 * μ.real univ^2)
  refine b.trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have p := mul_nonneg H.factor (H.nonneg j)
  have t := thin_area (g j) hu (sparse j)
  calc
    _ ≤ 8*μ.real univ^2*((N:ℝ)*(M*mass j)*(1/2*(24*u))) := by gcongr
    _ = _ := by ring

end FlagRecovery.Curve
