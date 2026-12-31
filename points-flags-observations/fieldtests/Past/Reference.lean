import Past.PastLaw

/-! # Coding of the reference and ergodicity -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Past
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Coding

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {ξ : (ℕ → A) → Ξ} {R : Ξ × A → Ξ}

structure Code (p : Measure A) (ν : Measure Ξ) (ξ : (ℕ → A) → Ξ) (R : Ξ × A → Ξ) : Prop where
  law : MeasurePreserving ξ (iid p) ν
  measurable : Measurable R
  recurse : ∀ᵐ w ∂iid p, ξ w = R (ξ (tailSeq 1 w),w 0)

variable (a : Code p ν ξ R)

lemma joint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (h : MeasurePreserving ξ (iid p) ν) :
    MeasurePreserving (fun x : (ℕ → A) × Ω ↦ (ξ x.1,x.2)) ((iid p).prod μ) (ν.prod μ) :=
  h.prod (MeasurePreserving.id _)

lemma new_letter (p : Measure A) [IsProbabilityMeasure p] :
    MeasurePreserving (fun x : Shift A ↦ (x.1,x.2 0)) (pair p) ((iid p).prod p) :=
  (MeasurePreserving.id _).prod (show MeasurePreserving first (iid p) p from
    ⟨measurable_first,first_law p⟩)

include a

theorem Code.update :
    ∀ᵐ x ∂(iid p).prod p, ξ (insert x) = R (ξ x.1, x.2) := by
  filter_upwards [(insert_preserves p).quasiMeasurePreserving.ae a.recurse] with x hx
  exact hx

theorem Code.stationary : (ν.prod p).map R = ν := by
  rw [← (joint p a.law).map_eq,Measure.map_map a.measurable (joint p a.law).measurable]
  refine (Measure.map_congr (show (R ∘ fun x ↦ (ξ x.1,x.2)) =ᵐ[(iid p).prod p] ξ ∘ insert
    from a.update.mono fun _ hx ↦ hx.symm)).trans ?_
  exact (a.law.comp (insert_preserves p)).map_eq

end Coding

section Skew

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {ξ : (ℕ → A) → Ξ} {R : Ξ × A → Ξ}

variable (a : Code p ν ξ R)

include a

theorem Code.ergodic [StandardBorelSpace A] [Nonempty A] :
    Ergodic (walk R) (ν.prod (iid p)) := by
  refine factor (Past.ergodic p) (joint (iid p) a.law) (measurable_walk a.measurable) ?_
  filter_upwards [(new_letter p).quasiMeasurePreserving.ae a.update] with x hx
  exact Prod.ext hx rfl

theorem Code.backward {P : Ξ × A → Ξ}
    (h : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1) :
    ∀ᵐ x ∂ν.prod (iid p), P (R (x.1,letter x),letter x) = x.1 := by
  have hb : MeasurePreserving (fun x : Ξ × (ℕ → A) ↦ (x.1,x.2 0)) (ν.prod (iid p)) (ν.prod p) := by
    haveI : IsProbabilityMeasure ν := by
      rw [← a.law.map_eq]
      exact Measure.isProbabilityMeasure_map a.law.measurable.aemeasurable
    exact (MeasurePreserving.id _).prod (show MeasurePreserving first (iid p) p from
      ⟨measurable_first,first_law p⟩)
  exact hb.quasiMeasurePreserving.ae h

end Skew

end Past
end
