import Radial.Affine

/-! # Couplings and exceptional sets in the two experiments -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Sections

variable {Λ Ω : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω]
    {ν : Measure Λ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b c : ℝ}

/-- Remove an arbitrary event at its full outer probability. -/
lemma exceptional {E T : Set Ω} (hc : μ.real Eᶜ ≤ c) (he : μ.real (E ∩ T) ≤ b) :
    μ.real T ≤ c+b := by
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add hc he))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_cases h : x ∈ E
  · exact Or.inr ⟨h,hx⟩
  exact Or.inl h

/-- The good subsets inside different sections need not be chosen
measurably. Use Fubini only for the original event. -/
theorem sections {T : Set (Λ × Ω)} (hm : MeasurableSet T)
    {G : Set Λ} (hc : ν.real Gᶜ ≤ c) (hb : 0 ≤ b)
    (he : ∀ y ∈ G, μ.real (Prod.mk y ⁻¹' T) ≤ b) :
    (ν.prod μ).real T ≤ c+b := by
  have hh : (ν.prod μ) T ≤ ν Gᶜ + ENNReal.ofReal b := by
    rw [Measure.prod_apply hm]
    let U := toMeasurable ν Gᶜ
    have hu : MeasurableSet U := measurableSet_toMeasurable _ _
    calc
      _ ≤ ∫⁻ y, U.indicator (fun _ ↦ (1:ℝ≥0∞)) y + ENNReal.ofReal b ∂ν := by
        apply lintegral_mono
        intro y
        dsimp only
        by_cases hy : y ∈ G
        · apply le_add_left
          simpa using ENNReal.ofReal_le_ofReal (he y hy)
        have hx : y ∈ U := subset_toMeasurable _ _ hy
        rw [Set.indicator_of_mem hx]
        exact (prob_le_one (μ := μ)).trans (le_add_of_nonneg_right (zero_le _))
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_indicator_const hu,lintegral_const]
        simp [U]
  have h := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_ofReal hb] at h
  exact h.trans (add_le_add hc le_rfl)

end Sections

section Plan

open LocalTest.Masked.FirstCut

/-- One finite scale. N is the coarse-to-fine ratio and r is the
fine mesh. M bounds the dual family. The exceptional cost δ applies
to each draw separately. -/
structure Plan where
  N : ℕ
  r : ℝ
  D : ℝ
  R : ℝ
  T : ℝ
  M : ℝ
  S : ℝ
  K : ℕ
  h : ℝ
  H : ℝ
  q : ℝ
  B : ℝ
  δ : ℝ

structure Plan.Valid (p : Plan) : Prop where
  refine : 1 < p.N
  mesh : 0 < p.r
  tube : 0 ≤ p.R
  dual : 0 ≤ p.M
  coarse : 0 ≤ p.T
  shift : 0 < p.S
  count : 0 < p.K
  band : 0 < p.h
  endpt : p.K * p.h ≤ p.H
  radius : p.K * p.h * (p.M*p.R+1) ≤ p.S
  decay : 0 ≤ p.q
  multiplicity : 0 ≤ p.B
  errors : 0 ≤ p.δ

namespace Plan

def slices (p : Plan) (d : ℕ) (θ : ℝ) :=
  Directions.budget d (width θ p.N) p.M p.R

def charge (p : Plan) (d m : ℕ) (θ : ℝ) :=
  cost m p.K p.B (spread d p.T) (p.slices d θ) p.q

def rule (p : Plan) {d : ℕ} {J : Type*} (g : Address d → J → Finset (Address d)) :=
  accepted p.r p.D p.N g

variable {p : Plan}

lemma Valid.lists (hp : Valid p) (d : ℕ) (θ : ℝ) : 0 ≤ p.slices d θ := by
  have hm := hp.dual
  have hr := hp.tube
  unfold slices Directions.budget width
  positivity

lemma Valid.nonneg (hp : Valid p) (d m : ℕ) (θ : ℝ) : 0 ≤ p.charge d m θ := by
  have ht := hp.coarse
  have hq := hp.decay
  have hb := hp.multiplicity
  have hl := hp.lists d θ
  unfold charge cost spread
  positivity

end Plan

end Plan

section Near

open LocalTest.Masked.FirstCut

variable {Λ Ω J : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω] [MeasurableSpace J]
    [Fintype J] [MeasurableSingletonClass J] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {p : Plan} {v : J → Block d} {g : Address d → J → Finset (Address d)}
    {θ : ℝ} {ρ : Measure (J × Block d)}

variable {σ : Measure J} {η : Measure (Block d)}

/-- Couple the observed label and pullback with an independent
axis and unperturbed tail. The joint error can include truncation
of an observable stopping rule. -/
def Near (p : Plan) (μ : Measure Ω) (σ : Measure J) (η : Measure (Block d))
    (ρ : Measure (J × Block d)) : Prop :=
  ∃ f u : Ω → J × Block d, MeasurePreserving f μ ρ ∧
    MeasurePreserving u μ (σ.prod η) ∧
    ∃ E : Set Ω, μ.real Eᶜ ≤ p.δ ∧
      ∀ z ∈ E, (f z).1 = (u z).1 ∧ dist (f z).2 (u z).2 < p.D * p.r

theorem Near.accept (h : Near p μ σ η ρ) (g : Address d → J → Finset (Address d)) :
    (σ.prod η).real (capture (atom (index (p.r*p.N)) (index p.r)) g) ≤
      p.δ + ρ.real (p.rule g) := by
  obtain ⟨f,u,hf,hu,E,he,ht⟩ := h
  rw [← hu.measureReal_preimage (capture_m (atom_m (index_m _) (index_m _)) g).nullMeasurableSet,
    Plan.rule,← hf.measureReal_preimage accepted_m.nullMeasurableSet]
  refine exceptional he (measureReal_mono ?_ (measure_ne_top _ _))
  intro z hz
  obtain ⟨hj,hd⟩ := ht z hz.1
  change f z ∈ accepted _ _ _ _
  change ((f z).1,(f z).2) ∈ accepted p.r p.D p.N g
  rw [hj]
  exact accepted_of_near hz.2 hd

end Near

section Away

open LocalTest.Masked.FirstCut

variable {Λ Ω J : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω] [MeasurableSpace J]
    [Fintype J] [MeasurableSingletonClass J] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {p : Plan} {v : J → Block d} {g : Address d → J → Finset (Address d)}
    {θ : ℝ} {ρ : Measure (J × Block d)}

/-- At fixed outside randomness the observed pullback can still
read the entire interior sample. The spectral bound, however, is
for the full interior law with no event imposed. -/
def Beam (p : Plan) (μ : Measure Ω) (v : J → Block d) (f : Ω → J × Block d) : Prop :=
  ∃ (a : Ω → ℝ) (W : J → Ω → ℝ) (b : ℝ) (y : Block d),
    (∀ j, Modes μ a (W j) p.h p.H p.q) ∧
    (∑ j, ∫ x, W j x ∂μ) ≤ p.B ∧
    ∃ E : Set Ω, μ.real Eᶜ ≤ p.δ ∧ ∀ x ∈ E,
      1 ≤ W (f x).1 x ∧ Motion v p.r p.D p.R p.T p.S p.N y b (a x) (f x).1 (f x).2

def Away (p : Plan) (ν : Measure Λ) (μ : Measure Ω) (v : J → Block d)
    (ρ : Measure (J × Block d)) : Prop :=
  ∃ f : Λ × Ω → J × Block d, MeasurePreserving f (ν.prod μ) ρ ∧
    ∃ G : Set Λ, ν.real Gᶜ ≤ p.δ ∧ ∀ z ∈ G, Beam p μ v (f ∘ Prod.mk z)

theorem Away.accept (hp : p.Valid)
    (hn : ∀ c j, Narrow (middle 1) (v j) p.R (p.slices d θ) (p.M*p.R+1) (g c j))
    (h : Away p ν μ v ρ) :
    ρ.real (p.rule g) ≤ p.δ + (p.δ + p.charge d (Fintype.card J) θ) := by
  obtain ⟨f,hf,G,hG,hu⟩ := h
  have hm : MeasurableSet (p.rule g) := accepted_m
  rw [← hf.measureReal_preimage hm.nullMeasurableSet]
  refine sections (hf.measurable hm) hG (add_nonneg hp.errors (hp.nonneg _ _ _)) ?_
  intro z hz
  obtain ⟨a,W,b,y,hp',hb,E,he,hw⟩ := hu z hz
  exact exceptional he (displaced hp' hp.band hp.count hp.endpt hp.radius hb hp.mesh
    (Nat.zero_lt_of_lt hp.refine) hp.coarse hp.shift (hp.lists d θ) hn
    (test := f ∘ Prod.mk z) hw)

end Away

end LocalTest.Masked.Radial
end
