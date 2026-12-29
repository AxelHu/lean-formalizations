import ActiveFaces

/-! An almost sure min-of-prices law with path-dependent centering errors. -/
noncomputable section
open MeasureTheory Filter Topology Set
open FlagRecovery.Barrier.Passage
namespace Critical.Ties

theorem scale_large : Tendsto iteratedScale atTop atTop := by
  have nt := tendsto_natCast_atTop_atTop (R := ℝ)
  exact Real.tendsto_sqrt_atTop.comp ((nt.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp nt)))

theorem normalized_error {u t : ℕ → ℝ} {d : ℝ}
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |u n - n * d - t n| ≤ C) :
    Tendsto (fun n : ℕ => u n / iteratedScale n -
      ((n:ℝ) / iteratedScale n * d + t n / iteratedScale n)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun n => C / iteratedScale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_large
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hC,scale_large.eventually_gt_atTop 0] with n hn pos
  rw [sub_zero, Real.norm_eq_abs, show u n / iteratedScale n -
      ((n:ℝ) / iteratedScale n * d + t n / iteratedScale n) =
        (u n - n * d - t n) / iteratedScale n by ring, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right hn pos.le

variable {Ω E I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def price (s : Set I) (p : I → ℝ) := sInf (p '' s)

theorem price_attained {s : Set I} (hs : s.Finite) (ne : s.Nonempty)
    (p : I → ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IsLeast ((fun i => (p i - c)/r) '' s) ((price s p - c)/r) := by
  have fin := hs.image p
  obtain ⟨i,hi,eq⟩ := (ne.image p).csInf_mem fin
  refine ⟨⟨i,hi,by simp only [price,eq]⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (csInf_le fin.bddBelow (mem_image_of_mem p hj)) c) hr.le

/-- Directly in unnormalized variables. Each direction may have its own null set. -/
theorem tied_fluctuation {s : Set I} (hs : s.Finite)
    (cost : Ω → ℕ → I → ℝ) (info : Ω → ℕ → ℝ)
    (mean : I → ℝ) (h : ℝ) (paid : IsLeast (mean '' s) h)
    (L : I → E) (T : Ω → ℕ → E →ₗ[ℝ] ℝ)
    (miss : 0 ∉ convexHull ℝ (L '' {i ∈ s | mean i = h}))
    (scalar : ∀ z : E, ∀ᵐ ω ∂μ, Peak (fun n => T ω n z / iteratedScale n) ‖z‖)
    (approx : ∀ i ∈ s, ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |cost ω n i - info ω n - n * (mean i - h) - T ω n (L i)| ≤ B) :
    ∃ v ∈ convexHull ℝ (L '' {i ∈ s | mean i = h}), 0 < ‖v‖ ∧
      (∀ z ∈ convexHull ℝ (L '' {i ∈ s | mean i = h}), ‖v‖ ≤ ‖z‖) ∧
      ∀ᵐ ω ∂μ, Peak (fun n => (price s (cost ω n) - info ω n) / iteratedScale n) ‖v‖ ∧
        limsup (fun n => (price s (cost ω n) - info ω n) / iteratedScale n) atTop = ‖v‖ := by
  let A (ω : Ω) (n : ℕ) := (iteratedScale n)⁻¹ • T ω n
  have eq (ω : Ω) (n : ℕ) (z : E) : A ω n z = T ω n z / iteratedScale n := by
    simp [A,inv_mul_eq_div]
  obtain ⟨j,hj,ej⟩ := paid.1
  have act : {i ∈ s | mean i = h}.Nonempty := ⟨j,hj,ej⟩
  have pos : ∀ z : E, ∀ᵐ ω ∂μ, Peak (fun n => A ω n z) ‖z‖ := by
    intro z
    simp only [eq]
    exact scalar z
  refine peak_of_scalar (g := fun ω n => (price s (cost ω n) - info ω n) / iteratedScale n)
    ((hs.sep _).image L) (act.image L) miss pos ?_
  have all : ∀ᵐ ω ∂μ, ∀ i ∈ s,
      (Peak (fun n => A ω n (L i)) ‖L i‖ ∧ Peak (fun n => A ω n (-(L i))) ‖-(L i)‖) ∧
      ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
        |cost ω n i - info ω n - n * (mean i - h) - T ω n (L i)| ≤ B := by
    apply hs.eventually_all.mpr
    intro i hi
    exact ((pos (L i)).and (pos (-(L i)))).and (approx i hi)
  filter_upwards [all] with ω hw
  have track := active_selection hs (drift := fun i => mean i - h)
    (u := fun i n => (cost ω n i - info ω n) / iteratedScale n)
    (g := fun n => (price s (cost ω n) - info ω n) / iteratedScale n)
    (fun i hi => sub_nonneg.mpr (paid.2 (mem_image_of_mem mean hi)))
    ⟨j,hj,sub_eq_zero.mpr ej⟩ (A := A ω) (L := L) (fun i hi => (hw i hi).1)
    (fun i hi => by
      simp only [eq]
      exact normalized_error (u := fun n => cost ω n i - info ω n)
        (t := fun n => T ω n (L i)) (hw i hi).2)
    ((scale_large.eventually_gt_atTop 0).mono fun n hn =>
      price_attained hs ⟨j,hj⟩ (cost ω n) (info ω n) hn)
  simpa only [sub_eq_zero] using track

end Critical.Ties
