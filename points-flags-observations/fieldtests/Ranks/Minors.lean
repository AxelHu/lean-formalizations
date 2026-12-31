import Jets.Affine
import SharpProbes

/-! # Analytic minors, a common regular set and a single certificate -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Minor

variable {I T W : Type} [Fintype I] [Fintype T] [DecidableEq T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set (I → ℝ)} {μ : Measure (I → ℝ)}

lemma analytic_det (m : (I → ℝ) → Matrix T T ℝ) (t : I → ℝ)
    (ha : ∀ i j, AnalyticAt ℝ (fun u ↦ m u i j) t) :
    AnalyticAt ℝ (fun u ↦ (m u).det) t := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  exact fun _ _ ↦ ha _ _

theorem witness (v : (I → ℝ) → T → W) (h : ∀ x ∈ U, ∀ i, AnalyticAt ℝ (fun u ↦ v u i) x)
    {a : I → ℝ} (ha : LinearIndependent ℝ (v a)) :
    ∃ g : (I → ℝ) → ℝ, AnalyticOnNhd ℝ g U ∧ g a ≠ 0 ∧
      ∀ x, g x ≠ 0 → LinearIndependent ℝ (v x) := by
  choose f hf using coordinate ha
  let L : W →ₗ[ℝ] (T → ℝ) := LinearMap.pi f
  let m := fun u ↦ Matrix.of (fun i ↦ L (v u i))
  have h₁ : m a = (1 : Matrix T T ℝ) := by
    ext i j
    rw [Matrix.one_apply]
    exact hf j i
  refine ⟨fun u ↦ (m u).det, ?_, by simp [h₁], ?_⟩
  · intro t ht
    apply analytic_det
    intro i j
    exact ((f j).toContinuousLinearMap.analyticAt _).comp (h t ht i)
  · intro x hx
    exact LinearIndependent.of_comp L (Matrix.linearIndependent_rows_of_det_ne_zero
      (A := m x) hx)

end Minor

section Generic

variable {I J W : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set (I → ℝ)} {μ : Measure (I → ℝ)}

variable {v : (I → ℝ) → J → W}

def possible (v : (I → ℝ) → J → W) (U : Set (I → ℝ)) (S : Finset J) : Prop :=
  ∃ x ∈ U, Strong (v x) S

/-- The full set does not depend on any pricing or choice of order. -/
theorem simultaneous (hμ : AnalyticNull μ U)
    (h : ∀ x ∈ U, ∀ j, AnalyticAt ℝ (fun u ↦ v u j) x) :
    ∀ᵐ x ∂μ, x ∈ U → possible v U = Strong (v x) := by
  classical
  have hS (S : Finset J) : ∀ᵐ x ∂μ, x ∈ U → possible v U S → Strong (v x) S := by
    by_cases hp : possible v U S
    · obtain ⟨a,ha,hs⟩ := hp
      obtain ⟨g,hg,he,hg'⟩ := witness (fun x (i : S) ↦ v x i.val)
        (fun x hx j ↦ h x hx j.val) hs
      have hz : ∀ᵐ x ∂μ, x ∉ {x ∈ U | g x = 0} :=
        ae_iff.mpr (by simpa using hμ g hg ⟨a,ha,he⟩)
      filter_upwards [hz] with x hx
      exact fun hx' _ ↦ hg' x (fun h₀ ↦ hx ⟨hx',h₀⟩)
    exact Eventually.of_forall fun _ _ hc ↦ (hp hc).elim
  filter_upwards [ae_all_iff.mpr hS] with x hx
  intro hu
  funext S
  exact propext ⟨hx S hu,fun hs ↦ ⟨x,hu,hs⟩⟩

lemma from_family {J : Type} [DecidableEq J] (w : J → W) :
    height (Strong w) = Columns.rk w := by
  have h : Strong w = Free (Columns.rk w) := funext fun S ↦ propext (strong_free w S)
  rw [h]
  exact funext (height_eq (Columns.linear_rank w))

theorem simultaneous_rank [DecidableEq J] (hμ : AnalyticNull μ U)
    (h : ∀ x ∈ U, ∀ j, AnalyticAt ℝ (fun u ↦ v u j) x) :
    ∀ᵐ x ∂μ, x ∈ U → height (possible v U) = Columns.rk (v x) := by
  filter_upwards [simultaneous hμ h] with x hx
  intro hu
  rw [hx hu,from_family]

end Generic

section Open

variable {I J W : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set (I → ℝ)} {μ : Measure (I → ℝ)}

variable {v : (I → ℝ) → J → W}

lemma in_open {g : (I → ℝ) → ℝ} (hg : AnalyticOnNhd ℝ g U)
    (hne : ∃ a ∈ U, g a ≠ 0) (hc : IsPreconnected U)
    {D : Set (I → ℝ)} (ho : IsOpen D) (hs : D ⊆ U) (hn : D.Nonempty) :
    ∃ a ∈ D, g a ≠ 0 := by
  by_contra! hall
  obtain ⟨a,ha,he⟩ := hne
  obtain ⟨x,hx⟩ := hn
  have hu : g =ᶠ[𝓝 x] fun _ ↦ 0 :=
    (eventually_mem_set.mpr (ho.mem_nhds hx)).mono hall
  exact he (hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc (hs hx) hu ha)

lemma mul_nonzero {f g : (I → ℝ) → ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (h₁ : ∃ a ∈ U, f a ≠ 0) (h₂ : ∃ a ∈ U, g a ≠ 0) :
    ∃ a ∈ U, f a * g a ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h₁
  have ht : ∀ᶠ x in 𝓝 a, x ∈ U ∧ f x ≠ 0 :=
    (eventually_mem_set.mpr (ho.mem_nhds ha)).and ((hf a ha).continuousAt.eventually_ne he)
  obtain ⟨D,hD,hdo,hd⟩ := _root_.mem_nhds_iff.mp ht
  obtain ⟨z,hz,hg'⟩ := in_open hg h₂ hc hdo (fun _ hx ↦ (hD hx).1) ⟨a,hd⟩
  exact ⟨z,(hD hz).1,mul_ne_zero (hD hz).2 hg'⟩

omit [Fintype J] in
lemma partial_certificate (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∀ j, AnalyticAt ℝ (fun u ↦ v u j) x) (L : Finset (Finset J)) :
    ∃ g : (I → ℝ) → ℝ, AnalyticOnNhd ℝ g U ∧ (∃ a ∈ U, g a ≠ 0) ∧
      ∀ x, g x ≠ 0 → ∀ S ∈ L, possible v U S → Strong (v x) S := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨fun _ ↦ 1,analyticOnNhd_const,⟨x,hx,one_ne_zero⟩,by simp⟩
  | @insert S L _ ih =>
    obtain ⟨f,hf,he,hu⟩ := ih
    by_cases hp : possible v U S
    · obtain ⟨x,hx,hs⟩ := hp
      obtain ⟨g,hg,hnz,hg'⟩ := witness (fun z (i : S) ↦ v z i.val)
        (fun z hz i ↦ h z hz i.val) hs
      refine ⟨fun a ↦ f a * g a,hf.mul hg,mul_nonzero ho hc hf hg he ⟨x,hx,hnz⟩,?_⟩
      intro a ha T ht
      rcases Finset.mem_insert.mp ht with rfl | hT
      · exact fun _ ↦ hg' a (right_ne_zero_of_mul ha)
      exact hu a (left_ne_zero_of_mul ha) T hT
    refine ⟨f,hf,he,?_⟩
    intro a ha T ht
    rcases Finset.mem_insert.mp ht with rfl | hT
    · exact fun hh ↦ (hp hh).elim
    exact hu a ha T hT

theorem certificate (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∀ j, AnalyticAt ℝ (fun u ↦ v u j) x) :
    ∃ g : (I → ℝ) → ℝ, AnalyticOnNhd ℝ g U ∧ (∃ a ∈ U, g a ≠ 0) ∧
      ∀ x ∈ U, g x ≠ 0 → possible v U = Strong (v x) := by
  classical
  obtain ⟨g,hg,hg',he⟩ := partial_certificate ho hc hn h Finset.univ
  refine ⟨g,hg,hg',fun x hx h₁ ↦ ?_⟩
  funext S
  exact propext ⟨he x h₁ S (Finset.mem_univ S),fun ht ↦ ⟨x,hx,ht⟩⟩

end Open

end LocalTest.Masked.Ranks
end
