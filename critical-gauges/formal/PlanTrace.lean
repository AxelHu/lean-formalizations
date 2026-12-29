import BlockPlan

/-! Trace rigidity for a contrast sampled at boundaries of an independent
random plan. The return index may depend on either stream. -/
noncomputable section
open MeasureTheory ProbabilityTheory Measure Filter Finset
namespace Critical.Shuffle

variable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {n E : Type*} [Fintype n] [DecidableEq n] [AddCommGroup E] [Module ℝ E]
    {V : Type*} [AddCommGroup V]

def boundary (B : Ω → Plan) (r : Ω × (ℕ → I) → ℕ → ℕ) (w : Ω × (ℕ → I)) (j : ℕ) :=
  (B w.1).cut (r w j)

theorem plan_trace (p : Measure I) [IsProbabilityMeasure p]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (B : Ω → Plan)
    (mc : ∀ i, Measurable fun w => (B w).cut i)
    (mp : ∀ n i, Measurable fun w => (B w).perm n i)
    (r : Ω × (ℕ → I) → ℕ → ℕ)
    {s : Set (SLg n)} (dense : DenseIn entries s)
    (h : Submonoid (SLg n × SLg n))
    (diag : ∀ u ∈ s, (u,u) ∈ h)
    (swap : ∀ u ∈ s, ∀ v ∈ s, (u*v,v*u) ∈ h)
    (L : E → V) (info : V) (tr : E) (F : E → (ℕ → I) → ℕ → ℝ) (cost : E → I → ℝ)
    (centred : ∀ z, L z = info → ∀ᵐ a ∂letters p, ∃ K, ∀ i,
      |F z a i - ∑ j ∈ range i, cost z (a j)| ≤ K)
    (clt : DenseIn (pair (entries (n := n))) (h : Set (SLg n × SLg n)) →
      ∀ z, (¬ ∃ t : ℝ, z = t • tr) → ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
      ρ ≠ Measure.dirac 0 ∧ TendstoInDistribution
        (contrast Prod.snd (exchanged (fun w => (B w).reorder)) (boundary B r) (F z))
        atTop id (fun _ => ν.prod (letters p)) ρ) :
    ∀ z, L z = info → ∃ t : ℝ, z = t • tr := by
  have hx : MeasurePreserving Prod.snd (ν.prod (letters p)) (letters p) :=
    ⟨measurable_snd,by simp⟩
  have hy := exchanged_law p ν (π := fun w => (B w).reorder)
    (Plan.measurable_index B mc mp) (fun w => (B w).reorder.injective)
  have t := trace_by_exchange hx hy (τ := boundary B r) dense h diag swap
    (fun z => L z - info) tr F (fun z a i => ∑ j ∈ range i, cost z (a j))
    (fun z hz => centred z (sub_eq_zero.mp hz))
    (fun z => ae_of_all _ fun w j => same_bill (cost z) w.2 (B w.1).reorder _
      ((B w.1).stable (r w j))) clt
  exact fun z hz => t z (sub_eq_zero.mpr hz)

end Critical.Shuffle
