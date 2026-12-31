import Paired.Homogeneous

/-! # Power bounds in the true linear span -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Evaluate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} {W : Type u} [MeasurableSpace W] [MeasurableSpace X]
    {p : Measure W} {μ : Measure X} {Y : X → ℝ} {a C c d L : ℝ}
    {Z : X → V} {b : Motion p μ Y a C}

abbrev Dual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def height (Z : X → V) (u : Dual V × X) := |u.1 (Z u.2)|

omit [MeasurableSpace W] [MeasurableSpace X] in
lemma height_close (v : Dual V) (hv : ‖v‖ = 1) {y z : V}
    (he : ‖y-z‖ ≤ d ∨ ‖y+z‖ ≤ d) : |v y| ≤ |v z| + d := by
  apply sub_le_iff_le_add'.mp
  rcases he with h|h
  · apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [← map_sub,← Real.norm_eq_abs]
    exact (v.le_opNorm _).trans (by rwa [hv,one_mul])
  · apply (abs_sub_abs_le_abs_add _ _).trans
    rw [← map_add,← Real.norm_eq_abs]
    exact (v.le_opNorm _).trans (by rwa [hv,one_mul])

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MeasurableSpace (Dual V)] [BorelSpace (Dual V)]

theorem height_obs (hm : Measurable Z) : Observation (height Z) where
  meas := by
    letI := FiniteDimensional.proper ℝ V
    letI := FiniteDimensional.proper ℝ (Dual V)
    have hc : Continuous (fun y : Dual V × V ↦ |y.1 y.2|) :=
      (continuous_fst.clm_apply continuous_snd).abs
    exact hc.measurable.comp (measurable_fst.prodMk (hm.comp measurable_snd))
  nn _ _ := abs_nonneg _
  cont x := by
    change Continuous (fun v : Dual V ↦ |v (Z x)|)
    exact (continuous_id.clm_apply (continuous_const (y := Z x))).abs
  scale r v x := by rw [height,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul]; rfl

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MeasurableSpace (Dual V)] [BorelSpace (Dual V)] in
lemma pull_guard (v : Dual V) {M N : V →L[ℝ] V}
    (h : ∀ x, M (N x) = x) : ‖v‖ ≤ ‖N‖ * ‖v.comp M‖ := by
  have he : (v.comp M).comp N = v := by ext x; simp [h]
  rw [mul_comm]
  exact (congrArg norm he).symm.trans_le ((v.comp M).opNorm_comp_le N)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MeasurableSpace (Dual V)] [BorelSpace (Dual V)] in
lemma pull_height (v : Dual V) {M : V →L[ℝ] V} {y z : V}
    (h : ∃ u : ℝ, M y = u • z ∧ |u| ≤ d) : |(v.comp M) y| ≤ d * |v z| := by
  obtain ⟨u,hu,he⟩ := h
  rw [ContinuousLinearMap.comp_apply,hu,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

end Evaluate

section Lifting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} {W : Type u} [MeasurableSpace W] [MeasurableSpace X]
    {p : Measure W} {μ : Measure X} {Y : X → ℝ} {a C c d L : ℝ}
    {Z : X → V} {b : Motion p μ Y a C}

structure Concentrated (b : Motion p μ Y a C) (Z : X → V) (c d L : ℝ) where
  err : X → Set (W × X)
  event : ∀ x, MeasurableSet (err x)
  rare : ∀ x, Y x ≤ L → (p.prod μ).real (err x) ≤ c/8
  close : ∀ x z, z ∉ err x →
    ‖Z (b.step z) - Z (b.step (z.1,x))‖ ≤ d ∨ ‖Z (b.step z) + Z (b.step (z.1,x))‖ ≤ d

variable [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]

structure Lift (b : Motion p μ Y a C) (Z : X → V) where
  M : W → V →L[ℝ] V
  N : W → V →L[ℝ] V
  measurable : Measurable M
  right : ∀ w y, M w (N w y) = y
  amp : W → ℝ
  project : ∀ w x, ∃ u : ℝ, M w (Z x) = u • Z (b.step (w,x)) ∧ |u| ≤ amp w
  cost : W → ℝ
  big : ∀ w, 1 ≤ cost w
  upper : ∀ w, ‖N w‖ * amp w ≤ cost w
  meas : Measurable cost
  moment : ∃ s : ℝ, 0 < s ∧ Integrable (fun w ↦ cost w ^ s) p

variable [MeasurableSpace (Dual V)] [BorelSpace (Dual V)] [FiniteDimensional ℝ V]

def Lift.change (h : Lift b Z) : Change b (height Z) where
  raw u := u.1.comp (h.M u.2)
  meas := by
    letI := FiniteDimensional.proper ℝ (V →L[ℝ] V)
    letI := FiniteDimensional.proper ℝ (Dual V)
    have hf : Continuous (fun z : Dual V × (V →L[ℝ] V) ↦ z.1.comp z.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hf.measurable.comp (measurable_fst.prodMk (h.measurable.comp measurable_snd))
  invCost w := ‖h.N w‖
  normCost := h.amp
  guard v w := pull_guard v (h.right w)
  read v w x := pull_height v (h.project w x)
  size := h.cost
  big := h.big
  upper := h.upper
  cost := h.meas
  moment := h.moment

def Concentrated.joint (h : Concentrated b Z c d L) : Joint b (height Z) c d L where
  err := h.err
  event := h.event
  rare := h.rare
  close x z he v hv := height_close v hv (h.close x z he)

end Lifting

section Tensor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Y : X → ℝ} {a C : ℝ}
    {Z : X → V}
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    [IsProbabilityMeasure μ] {ι : Type*} {W : ι → Type u}
    [∀ i, MeasurableSpace (W i)] {p : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (p i)]

/-- Equation (8.20) for arbitrary measurable lifts, once the stated
one-block properties and qualitative spanning are supplied. -/
theorem tensor (hm : Measurable Z) (s : Drift μ Y)
    (ha : a < 1) (hC : 0 ≤ C)
    (span : ∀ v : Dual V, (∀ᵐ x ∂μ, v (Z x) = 0) → v = 0)
    (blocks : ∀ c d L, 0 < c → c ≤ 1 → 0 < d → 0 ≤ L →
      ∃ i, ∃ b : Motion (p i) μ Y a C, Nonempty (Lift b Z) ∧
        Nonempty (Concentrated b Z c d L)) :
    Power μ (onUnit (height Z)) := by
  letI : MeasurableSpace (Dual V) := borel _
  letI : BorelSpace (Dual V) := ⟨rfl⟩
  apply uniform (p := p) (height_obs hm) s ha hC
  · intro v hv hz
    exact hv (span v (hz.mono fun _ hx ↦ abs_eq_zero.mp hx))
  · intro c d L hc hc' hd hL
    obtain ⟨i,b,⟨l⟩,⟨m⟩⟩ := blocks c d L hc hc' hd hL
    exact ⟨i,b,⟨l.change⟩,⟨m.joint⟩⟩

omit [FiniteDimensional ℝ V] [Nontrivial V] [BorelSpace V] [MeasurableSpace V]
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)] [IsProbabilityMeasure μ] in
lemma height_bound (h : Power μ (onUnit (height Z))) :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ v : Dual V, ‖v‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {x | |v (Z x)| ≤ t} ≤ K * t^β := by
  obtain ⟨β,K,hβ,hK,h⟩ := h
  exact ⟨β,K,hβ,hK,fun v hv ↦ h ⟨v,hv⟩⟩

end Tensor

end Paired
end
