import FlagTrials.Polynomial

/-! # Conversion between fixed reports and a single measurable choice -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise

section Switch

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

variable {U : Type*} [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    {Q G : Ω → U} {B : Set Ω} {y : Ω → Y} {r : Block d}

lemma compare_loss (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hy : Measurable y) (hB : MeasurableSet B) (hq : Measurable Q) (hg : Measurable G)
    (h : MeshCounts.On B y Q G c) (t : ℝ) :
    μ {x | x ∈ B ∧ ¬loss (post μ y x) G x - loss (post μ y x) Q x ≤ c+t} ≤ mass (-t) := by
  refine le_trans (measure_mono_ae ?_) (MeshCounts.bound μ hy hB hq hg h t)
  filter_upwards [Angular.post_positive μ hy (pair_m hq hg)] with x hx
  exact fun ha ↦ ⟨ha.1,fun he ↦ ha.2 ((extra_low hx).trans he)⟩

lemma two_loss (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hy : Measurable y) (hB : MeasurableSet B) (hq : Measurable Q) (hg : Measurable G)
    (h : MeshCounts.On B y Q G c) (h' : MeshCounts.On B y G Q c) (t : ℝ) :
    μ {x | x ∈ B ∧ ¬|loss (post μ y x) G x - loss (post μ y x) Q x| ≤ c+t} ≤ 4 * mass (-t) := by
  have h₁ := compare_loss μ hy hB hq hg h t
  have h₂ := compare_loss μ hy hB hg hq h' t
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  · rintro x ⟨hx,hn⟩
    by_contra hh
    have ha : loss (post μ y x) G x - loss (post μ y x) Q x ≤ c+t :=
      Classical.byContradiction fun he ↦ hh (.inl ⟨hx,he⟩)
    have hb : loss (post μ y x) Q x - loss (post μ y x) G x ≤ c+t :=
      Classical.byContradiction fun he ↦ hh (.inr ⟨hx,he⟩)
    exact hn (abs_le.mpr ⟨by linarith only [hb],ha⟩)
  rw [← two_mul]
  exact mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 4) _

omit [Nonempty A] in
lemma switch (D : Record μ v T a) (hF : BorelFrame F) (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x))
    (k : ℕ) (s r : Block d) (hc : 0 ≤ c) (t : ℝ) :
    μ {x | ¬(Gap s r c ∧ Gap r s c →
      |surprise μ v a T x (report F r) k - surprise μ v a T x (report F s) k| ≤
        FlagTiles.price d (1+c*FlagTiles.diameter d)+t)} ≤ 4 * mass (-t) := by
  by_cases hc' : Gap s r c ∧ Gap r s c
  · obtain ⟨B,hB,hx,hh⟩ := full_part hl
    have h := two_loss μ (past_m D k) hB (report_m hF s) (report_m hF r)
      (conditional_mesh _ hh hc'.1 hc) (conditional_mesh _ hh hc'.2 hc) t
    refine le_trans (measure_mono_ae ?_) h
    filter_upwards [hx] with x hu
    exact fun hn ↦ ⟨hu,fun hv ↦ hn (fun _ ↦ hv)⟩
  simp [hc']

end Switch

section Coincidence

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

variable {U : Type*} [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    {Q G : Ω → U} {B : Set Ω} {y : Ω → Y}

omit [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace U] [StandardBorelSpace Ω]
    [Nonempty Ω] [StandardBorelSpace Y] [Countable U] [MeasurableSingletonClass U] in
lemma agreement (y : Ω → Y) (h : ∀ x ∈ B, Q x = G x) : MeshCounts.On B y Q G 0 := by
  intro _ q
  refine ⟨{q},by simp,?_⟩
  exact fun x hx he ↦ Finset.mem_singleton.mpr ((h x hx.2).symm.trans he)

lemma coincidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hy : Measurable y) (hq : Measurable Q) (hg : Measurable G) (t : ℝ) :
    μ {x | ¬(Q x = G x → |loss (post μ y x) G x - loss (post μ y x) Q x| ≤ t)} ≤
      4 * mass (-t) := by
  haveI : MeasurableEq U := inferInstance
  have h := two_loss μ hy (measurableSet_eq_fun hq hg) hq hg
    (agreement y fun _ hx ↦ hx) (agreement y fun _ hx ↦ Eq.symm hx) t
  simpa only [Classical.not_imp,mem_setOf_eq,zero_add] using h

omit [Nonempty A] in
theorem sample_selection (D : Record μ v T a) (hF : BorelFrame F)
    {Q : ℕ → Ω → FlagTiles.Label d} (hq : ∀ n, Measurable (Q n)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ k ≤ n, ∀ z, short n z → report F (power z) x = Q n x →
      |surprise μ v a T x (Q n) k - surprise μ v a T x (report F (power z)) k| ≤
        priceAt n (amount d n) :=
  simultaneous μ _ (fun n k z t ↦ coincidence μ (past_m D k) (report_m hF (power z))
    (hq n) t)

end Coincidence

end FlagTrials
end
