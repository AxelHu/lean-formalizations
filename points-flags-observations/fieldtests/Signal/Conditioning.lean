import Signal.Scalar

/-! # Conditional estimates at the updated inverse reference -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section KernelTarget

open Fibres

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] {ν : Measure Ξ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y} {Z : Ξ × Ω → ℝ} {β : ℝ}

theorem conditional [StandardBorelSpace Y] (hz : Measurable Z)
    (h : ∀ κ : Kernel (Ξ × Y) ℝ, IsMarkovKernel κ →
      ∀ᵐ x ∂ν.prod μ, Mesh.Lower (κ (key f x)) id β (Z x)) :
    ∀ᵐ x ∂ν.prod μ, Local μ f Z β x := by
  let H := fun a : (Ξ × Y) × Ω ↦ Z (a.1.1,a.2)
  have hH : Measurable H := hz.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let κ := (Kernel.id ×ₖ Fibres.given μ f).map H
  filter_upwards [h κ (Kernel.IsMarkovKernel.map _ hH)] with x hx
  rw [show κ (key f x) = _ from transform_sample _ hH (key f x)] at hx
  intro s hs
  filter_upwards [hx s hs] with r hr
  rw [Measure.map_apply (show Measurable (fun t ↦ H (key f x,t)) from
      hH.comp (measurable_const.prodMk measurable_id))
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)] at hr
  exact hr

theorem from_tape {A : Type*} [MeasurableSpace A] {R : Ξ × A → Ξ}
    {f : Ξ × (ℕ → A) → Y} {Z : Ξ × (ℕ → A) → ℝ} (hz : Measurable Z) :
    ∃ G : (Ξ × Y) × (ℕ → A) → ℝ, Measurable G ∧
      ∀ x, G (key f x, tape (walk R) letter x) = Z x := by
  refine ⟨fun z ↦ Z (z.1.1,z.2),
    hz.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro x
  rw [tape_walk R]
  rfl

end KernelTarget

section AdjacentCaps

open Fibres LocalTest.Masked.CutRecovery LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {A : Type u} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [MeasurableSpace Y] [StandardBorelSpace Y] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {f : Ξ × (ℕ → A) → Y} {Z : Ξ × (ℕ → A) → ℝ}
    {d : ℕ} {X : Ξ × (ℕ → A) → Frame d} {r : ℝ}

/-- Conditional lower dimension at the actual updated reference. -/
theorem coordinate (D : Chart ν p R (key f))
    (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (ht : Ergodic (walk R) (ν.prod (iid p))) (hz : Measurable Z)
    (H : Scalar (ν.prod (iid p)) (key f) (walk R) letter Z)
    (hnd : ¬∃ b : Ξ × Y → ℝ, Measurable b ∧
      ∀ᵐ x ∂ν.prod (iid p), b (x.1,f x) = Z x) :
    ∃ β : ℝ, 0 < β ∧ ∀ᵐ x ∂ν.prod (iid p), Local (iid p) f Z β x := by
  obtain ⟨G,hG,h⟩ := from_tape (R := R) (f := f) hz
  obtain ⟨β,hβ,hl⟩ := scalar (D.record hR hs) ht hz H
    ⟨G,hG,ae_of_all _ h⟩ hnd
  exact ⟨β,hβ,conditional hz hl⟩

/-- All adjacent coordinates, with one exponent chosen before the
reference and without any assumption on conditional interval masses. -/
theorem simple_caps (D : Chart ν p R (key f))
    (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (ht : Ergodic (walk R) (ν.prod (iid p))) (hX : BorelFrame X)
    (H : ∀ k j : Fin d, k.val+1 = j.val →
      Scalar (ν.prod (iid p)) (key f) (walk R) letter (simple X k j))
    (hnd : ∀ k j : Fin d, k.val+1 = j.val → ¬∃ b : Ξ × Y → ℝ, Measurable b ∧
      ∀ᵐ x ∂ν.prod (iid p), b (x.1,f x) = simple X k j x)
    (hr : 0 < r) :
    ∃ J : ℝ, 0 < J ∧ SimpleCaps ν p f X r J := by
  have h (k j : Fin d) : ∀ᶠ J : ℝ in 𝓝[>] 0, k.val+1 = j.val →
      Mesh.Large (ν.prod (iid p)) (fun n ↦ safe (iid p) f (simple X k j) (Mesh.depth r n)
        (mass (-J*n))) := by
    by_cases hk : k.val+1 = j.val
    · have hz : Measurable (simple X k j) := hX j k
      obtain ⟨β,hβ,hl⟩ := coordinate D hR hs ht hz (H k j hk) (hnd k j hk)
      have hf : Measurable f := measurable_snd.comp D.observable
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (mul_pos hβ hr))] with J hJ
      intro _
      have h' := safe_large hf hz hl hr (sub_pos.mpr (show J < β*r from hJ))
      rwa [show β*r - J - β*r = -J by ring] at h'
    · exact Eventually.of_forall (fun _ he ↦ (hk he).elim)
  have h' : ∀ᶠ J : ℝ in 𝓝[>] 0, SimpleCaps ν p f X r J :=
    eventually_all.mpr (fun k ↦ eventually_all.mpr (h k))
  have hp : ∀ᶠ J : ℝ in 𝓝[>] 0, 0 < J := self_mem_nhdsWithin
  exact (hp.and h').exists

end AdjacentCaps

end Signal
end
