import SharpASIP

/-!
## Real one-step martingale differences

All scalar cocycles on all branches are placed in a single L² space.
The construction uses an adapted representative of each equivalence class.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {θ : Ω ≃ᵐ Ω} {H : Past Ω} {x y : Lp ℝ 2 μ}

/-- A one-step difference is adapted, and has integral zero on every
past event. The representative matters for adaptedness. -/
def Tick (H : Past Ω) (θ : Ω ≃ᵐ Ω) (x : Lp ℝ 2 μ) :=
  ∃ f : Ω → ℝ, Measurable[H.sets.comap θ] f ∧
    f =ᵐ[μ] (fun ω => x ω) ∧ ∀ s, MeasurableSet[H.sets] s → (∫ ω in s, f ω ∂μ) = 0

theorem tick_zero (H : Past Ω) (θ : Ω ≃ᵐ Ω) (μ : Measure Ω) :
    Tick H θ (0 : Lp ℝ 2 μ) :=
  ⟨fun _ => 0,measurable_const,(Lp.coeFn_zero ℝ 2 μ).symm,fun _ _ => by simp⟩

theorem Tick.smul (hx : Tick H θ x) (a : ℝ) : Tick H θ (a • x) := by
  obtain ⟨f,mf,eq,z⟩ := hx
  refine ⟨fun ω => a * f ω, measurable_const.mul mf,?_,fun s hs => ?_⟩
  · filter_upwards [eq,Lp.coeFn_smul a x] with ω e h
    simp only [h,Pi.smul_apply,smul_eq_mul,e]
  · rw [integral_const_mul,z s hs,mul_zero]

variable [IsProbabilityMeasure μ]

theorem Tick.add (hx : Tick H θ x) (hy : Tick H θ y) : Tick H θ (x + y) := by
  obtain ⟨f,mf,eq,z⟩ := hx
  obtain ⟨g,mg,eq',z'⟩ := hy
  refine ⟨fun ω => f ω + g ω,mf.add mg,?_,fun s hs => ?_⟩
  · filter_upwards [eq,eq',Lp.coeFn_add x y] with ω e e' h
    simp only [h,Pi.add_apply,e,e']
  · have fi : Integrable f μ := ((Lp.memLp x).integrable (by norm_num)).congr eq.symm
    have gi : Integrable g μ := ((Lp.memLp y).integrable (by norm_num)).congr eq'.symm
    rw [integral_add fi.integrableOn gi.integrableOn,z s hs,z' s hs,add_zero]

theorem ticks_span {Z : Set (Lp ℝ 2 μ)} (h : ∀ z ∈ Z, Tick H θ z) :
    ∀ z : Submodule.span ℝ Z, Tick H θ z.val := by
  rintro ⟨z,hz⟩
  exact Submodule.span_induction (p := fun x _ => Tick H θ x) h (tick_zero H θ μ)
    (fun _ _ _ _ a b => a.add b) (fun r _ _ a => a.smul r) hz

omit [IsProbabilityMeasure μ] in
theorem lp_sum {ι : Type*} (s : Finset ι) (u : ι → Lp ℝ 2 μ) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, u i) ω = ∑ i ∈ s, u i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Lp.coeFn_zero ℝ 2 μ
  | @insert i s out ih =>
    simp only [sum_insert out]
    filter_upwards [ih,Lp.coeFn_add (u i) (∑ j ∈ s, u j)] with ω eq step
    simp only [step,Pi.add_apply,eq]

end FlagRecovery.Barrier.Passage.Sharp
end
