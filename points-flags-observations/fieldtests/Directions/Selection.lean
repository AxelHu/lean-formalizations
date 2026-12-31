import Directions.Increments

/-! # Strict deficit gives uniformly short directional lists -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Result

variable {Y C A : Type*} [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSpace A] [MeasurableSingletonClass C] [MeasurableSingletonClass A]
    {μ : Measure Y} [IsProbabilityMeasure μ] {c : Y → C} {f : Y → A} {r : ℝ}

variable [Countable C] [Countable A]

variable {J E : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Measure J} [IsProbabilityMeasure σ]
    {d : ℕ} [NeZero d] {T R M β ε : ℝ} {v : C → J → E}

/-- The local directional lists from a strict saving. The two coarse
entropies may be infinite. No comparison of grid entropies in moving
coordinate systems and no dimension assumption on the direction law
is needed. The same test controls every translated line. -/
theorem strict_lists (hc : Measurable c) (hf : Measurable f)
    (hr : 0 < r) (hε : ε ≤ 1) (hgap : increment μ c f ≤ ENNReal.ofReal ((1-ε)*r))
    (hT : 0 ≤ T) (htree : exp r < T^d) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hβ : 0 ≤ β) (B : C → Fin d → Set J)
    (hσ : ∀ z i, ENNReal.ofReal β ≤ σ (B z i))
    (hd : ∀ z, ∀ e : Fin d → J, (∀ i, e i ∈ B z i) → Dual (v z ∘ e) M)
    (x : C → A → E) :
    ∃ g : C → J → Finset A,
      (∀ z j, Narrow (x z) (v z j) R (budget d T M R) (M*R+1) (g z j)) ∧
      MeasurableSet (capture (atom c f) g) ∧
      β * ε ≤ d * (σ.prod μ).real (capture (atom c f) g) := by
  obtain ⟨S,hS,hl⟩ := occupied_lower hc hf hr
    (mul_nonneg (sub_nonneg.mpr hε) hr.le) hgap
  rw [measureReal_compl (occupied_m hc hf S),probReal_univ] at hl
  have hh : ε ≤ μ.real (occupied c f S) := by
    linarith only [le_of_mul_le_mul_right hl hr]
  have hp : Pairwise (Function.onFun Disjoint (fun z ↦ cells (atom c f z) (S z))) := by
    intro z z' h
    apply Set.disjoint_left.mpr
    intro y h₁ h₂
    obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp h₁
    obtain ⟨a',_,ha'⟩ := mem_iUnion₂.mp h₂
    exact h (congrArg Prod.fst ((show pair c f y = (z,a) from ha).symm.trans
      (show pair c f y = (z',a') from ha')))
  obtain ⟨g,hg,hu,h⟩ := lists hR hM hT B hσ hd (fun z ↦ (hS z).trans_lt htree)
    (atom_m hc hf) hp μ x
  refine ⟨g,fun z j ↦ (hg z j).2,hu,?_⟩
  have hy' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hβ,ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hy'
  exact (mul_le_mul_of_nonneg_left hh hβ).trans hy'

end Result

end LocalTest.Masked.Directions
end
