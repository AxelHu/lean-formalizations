import Descent.Paths

/-! # High-mass inner images, transport of tracking and measurable repair -/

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

section Image

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
/-- Descent of a measurable high-probability event, with an actual
witness in every fibre of the chosen measurable inner image. -/
theorem inner_image [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    (hL : MeasurePreserving L p q) {S : Set A} (hS : MeasurableSet S) :
    ∃ V : Set G, MeasurableSet V ∧ q.real Vᶜ ≤ p.real Sᶜ ∧ V ⊆ L '' S := by
  letI := upgradeStandardBorel G
  let E := {z : G × A | z.2 ∈ S ∧ L z.2 = z.1}
  have he : MeasurableSet E :=
    (measurable_snd hS).inter (measurableSet_eq_fun
      (hL.measurable.comp measurable_snd) measurable_fst)
  let K := posterior p L id
  let V := {g : G | 0 < K g (Prod.mk g ⁻¹' E)}
  have hV : MeasurableSet V :=
    measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left he)
  have hc : p S ≤ q V := by
    have ht : q ⊗ₘ K = p.map fun a => (L a,a) := by
      rw [← hL.map_eq]
      exact (joint_posterior measurable_id).symm
    have h : (q ⊗ₘ K) E = p S := by
      rw [ht,Measure.map_apply (show Measurable fun a => (L a,a) from
        hL.measurable.prodMk measurable_id) he]
      simp [E,preimage]
    rw [← h,Measure.compProd_apply he]
    calc
      _ ≤ ∫⁻ g, V.indicator (fun _ => (1:ℝ≥0∞)) g ∂q := by
        apply lintegral_mono
        intro g
        by_cases hg : g ∈ V
        · rw [indicator_of_mem hg]
          exact prob_le_one
        rw [indicator_of_notMem hg]
        exact le_of_not_gt hg
      _ = _ := by rw [lintegral_indicator_const hV,one_mul]
  refine ⟨V,hV,?_,?_⟩
  · rw [measureReal_compl hV,measureReal_compl hS]
    exact sub_le_sub (by simp [Measure.real])
      (ENNReal.toReal_mono (measure_ne_top _ _) hc)
  intro g hg
  have hp : (Prod.mk g ⁻¹' E).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    exact (ne_of_gt (show 0 < K g (Prod.mk g ⁻¹' E) from hg)) (by rw [h,measure_empty])
  obtain ⟨a,ha⟩ := hp
  exact ⟨a,ha⟩

end Image

section Lift

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    {v : (ℕ → A) → Y} {T : Set A}
variable {I : Type*} [Fintype I] [DecidableEq I] [Monoid G]
    {g : G → Basis I}
/-- The measurable core of the image is sufficient. The integer tags
themselves have never required a measurable choice. -/
theorem tracking_step [StandardBorelSpace Y] (hL : MeasurePreserving L p q)
    (hv : Measurable v) (hy : Measurable y) (he : ∀ᵐ w ∂iid p, v w = y (steps L w))
    (h : Tracked (iid p) v (fun n => (g ∘ position L) ∘ takeWord n)) :
    Tracked (iid q) y (fun n => (g ∘ position id) ∘ takeWord n) := by
  classical
  letI := upgradeStandardBorel Y
  intro ε σ hε hσ
  filter_upwards [h ε σ hε hσ] with n hn
  obtain ⟨U,t,Z,hU,hu,hx⟩ := hn
  let D := {w | v w = y (steps L w)}
  have hD : MeasurableSet D := measurableSet_eq_fun hv (hy.comp (steps_law hL).measurable)
  obtain ⟨V,hV,hv',hV'⟩ := inner_image (steps_law hL) (hU.inter hD)
  let j (w : ℕ → G) : I → ℤ := if hw : w ∈ V then t (hV' hw).choose else 0
  refine ⟨V,j,Z,hV,?_,?_⟩
  · refine hv'.trans (le_trans (le_of_eq (measureReal_congr ?_)) hu)
    filter_upwards [he] with w hw
    change (w ∉ U ∩ D) = (w ∉ U)
    simp [D,hw]
  intro w hw
  let a := (hV' hw).choose
  obtain ⟨⟨ha,hz⟩,hw'⟩ := (hV' hw).choose_spec
  have hj : j w = t a := dif_pos hw
  rw [hj,← hw']
  change v a = y (steps L a) at hz
  rw [← hz]
  exact hx a ha

omit [IsProbabilityMeasure q] [Monoid G] [Nonempty A] [StandardBorelSpace A] [StandardBorelSpace G] in
theorem law_step (hL : MeasurePreserving L p q)
    (hy : Measurable y) (he : ∀ᵐ w ∂iid p, v w = y (steps L w)) :
    (iid p).map v = (iid q).map y := by
  rw [← (steps_law hL).map_eq,Measure.map_map hy (steps_law hL).measurable]
  exact Measure.map_congr he

end Lift

section Any

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
/-- On standard Borel spaces the reverse implication for almost sure
pullback holds even for a predicate with no supplied measurability. -/
theorem port_any [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    (hL : MeasurePreserving L p q) {P : G → Prop} (h : ∀ᵐ a ∂p, P (L a)) :
    ∀ᵐ g ∂q, P g := by
  filter_upwards [image_full (T := {a | P (L a)}) hL h] with g hg
  obtain ⟨a,ha,rfl⟩ := hg
  exact ha

/-- A possibly nonmeasurable factor of a Borel reading can be
replaced by a Borel map when the output is measurable. -/
theorem repair [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G]
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {z : A → Z} {f : G → Z} (hL : Measurable L) (hz : Measurable z)
    (h : ∀ᵐ a ∂p, z a = f (L a)) :
    ∃ d : G → Z, Measurable d ∧ ∀ᵐ a ∂p, d (L a) = z a := by
  apply (dirac_iff hL hz).mp
  let g (a : A) := (L a,z a)
  have hg : Measurable g := hL.prodMk hz
  haveI : IsProbabilityMeasure (p.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have he : ∀ᵐ r ∂p.map g, r.2 = f r.1 :=
    port_any (show MeasurePreserving g p (p.map g) from ⟨hg,rfl⟩) h
  unfold g at he
  rw [joint_posterior hz] at he
  filter_upwards [Measure.ae_ae_of_ae_compProd he] with x hx
  refine ⟨f x,?_⟩
  have hm := Measure.map_congr (mβ := ‹MeasurableSpace Z›)
    (show (id : Z → Z) =ᵐ[posterior p L z x] fun _ => f x from hx)
  rwa [Measure.map_id,Measure.map_const,measure_univ,one_smul] at hm

end Any

end LocalTest.Masked.Descent
end
