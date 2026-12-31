import Descent.Images

/-! # Transport of adapted frames and matrix budgets -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Descent
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

section Frame

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    {I : Type*} [Fintype I] [LinearOrder I]
/-- Replace the prescribed frame on a null set. The exceptional
values are reset to the identity, so no determinant test or measurable
inversion on a space of matrices is needed. -/
theorem measurable_frame (hL : MeasurePreserving L p q) {F : A → Basis I}
    {R : G → Basis I} (hf : BorelFrame F) (h : ∀ᵐ a ∂p, F a = R (L a)) :
    ∃ d : G → Basis I, BorelFrame d ∧ ∀ᵐ g ∂q, d g = R g := by
  classical
  have hm : Measurable (fun a => flat (F a).val) :=
    measurable_pi_lambda _ (fun i => hf i.1 i.2)
  obtain ⟨f,hf',he⟩ := repair (f := fun g => flat (R g).val) hL.measurable hm
    (h.mono (fun _ ha => by rw [ha]))
  have ha : ∀ᵐ g ∂q, f g = flat (R g).val := by
    apply port_any hL
    filter_upwards [he,h] with a hu hz
    exact hu.trans (by rw [hz])
  let N := toMeasurable q {g | f g ≠ flat (R g).val}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hn : q N = 0 := by unfold N; rw [measure_toMeasurable]; exact ae_iff.mp ha
  let d := N.piecewise (fun _ => (1 : Basis I)) R
  refine ⟨d,?_,?_⟩
  · intro i j
    have he' : (fun g => (d g).val i j) =
        N.piecewise (fun _ => (1 : Square I) i j) (fun g => f g (i,j)) := by
      funext g
      by_cases hg : g ∈ N
      · simp [d,hg]
      have h' : f g = flat (R g).val := by
        by_contra hx
        exact hg (subset_toMeasurable _ _ hx)
      simp [d,hg,h',flat]
    rw [he']
    exact Measurable.piecewise hN measurable_const ((measurable_pi_apply _).comp hf')
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with g hg
  exact piecewise_eq_of_notMem _ _ _ hg

end Frame

section Adapted

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    {I : Type*} [Fintype I] [LinearOrder I]
variable [Group G] {g : G → Basis I} {F : (ℕ → A) → Basis I}
theorem budget_step (hL : MeasurePreserving L p q)
    (h : Budget p (Walk g L)) : Budget q (Walk g id) := by
  intro ε hε σ hσ
  filter_upwards [h ε hε σ hσ] with n hn
  obtain ⟨U,hU,hu,hx⟩ := hn
  obtain ⟨V,hV,hv,ht⟩ := inner_image (steps_law hL) hU
  refine ⟨V,hV,hv.trans hu,?_⟩
  intro w hw
  obtain ⟨a,ha,rfl⟩ := ht hw
  exact hx a ha

/-- Transport both geometric inputs without a measurable choice
of a lift of each step and without any countability of the raw letters. -/
theorem adapted_step (hL : MeasurePreserving L p q)
    {R : (ℕ → G) → Basis I} (hf : ∀ᵐ w ∂iid p, F w = R (steps L w))
    (h : Adapted p (Walk g L) F) :
    ∃ d : (ℕ → G) → Basis I, Adapted q (Walk g id) d ∧ ∀ᵐ u ∂iid q, d u = R u := by
  obtain ⟨d,hd,he⟩ := measurable_frame (steps_law hL) h.frame hf
  have hx : ∀ᵐ w ∂iid p, F w = d (steps L w) := by
    filter_upwards [hf,(steps_law hL).quasiMeasurePreserving.ae he] with w hw hz
    exact hw.trans hz.symm
  refine ⟨d,⟨hd,?_,?_⟩,he⟩
  · intro n
    apply port_any (steps_law hL)
    filter_upwards [h.triangular n,hx,(shift_law p n).quasiMeasurePreserving.ae hx]
      with w hw hz ht
    unfold triangle at hw
    rw [hz,ht] at hw
    exact hw
  intro i b hb
  apply h.spanning i b
  filter_upwards [(steps_law hL).quasiMeasurePreserving.ae hb,hx] with w hw hz
  rw [hz]
  exact hw

end Adapted

end LocalTest.Masked.Descent
end
