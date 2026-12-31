import Descent.Information

/-! # Restoring a raw prefix from the observable experiment -/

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

section Word

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {k : ℕ}
def packet (L : A → G) (k : ℕ) (u : Fin k → A) := L ∘ u

theorem packet_meas (hL : Measurable L) (k : ℕ) : Measurable (packet L k) :=
  measurable_pi_lambda _ fun i => hL.comp (measurable_pi_apply i)

abbrev front (p : Measure A) [IsProbabilityMeasure p] (k : ℕ) :=
  (iid p).map (takeWord k)

instance front_prob (p : Measure A) [IsProbabilityMeasure p] (k : ℕ) :
    IsProbabilityMeasure (front p k) :=
  Measure.isProbabilityMeasure_map (measurable_takeWord k).aemeasurable

theorem front_law (hL : MeasurePreserving L p q) (k : ℕ) :
    MeasurePreserving (packet L k) (front p k) (front q k) := by
  refine ⟨packet_meas hL.measurable k,?_⟩
  unfold front
  rw [Measure.map_map (packet_meas hL.measurable _) (measurable_takeWord _),
    ← (steps_law hL).map_eq,Measure.map_map (measurable_takeWord _) (steps_law hL).measurable]
  rfl

theorem join_meas (k : ℕ) : Measurable (Probe.joinAt (A := A) k) :=
  measurable_snd.comp ((measurable_glue measurable_id k).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

omit [MeasurableSpace G] [MeasurableSpace A] in
theorem join_steps (L : A → G) (k : ℕ) (z : (ℕ → A) × (ℕ → A)) :
    Probe.joinAt k (packet L k (takeWord k z.1), steps L z.2) =
      steps L (Probe.splice k z) := by
  funext i
  simp only [Probe.joinAt,Probe.splice,steps,packet,glueMarks,Function.comp_apply]
  split <;> rfl

end Word

section Branch

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Group G] [MulAction G Y] [MeasurableSMul₂ G Y] {v : (ℕ → A) → Y}
def response (k : ℕ) (y : (ℕ → G) → Y) (g : G) (z : (Fin k → G) × (ℕ → G)) :=
  g • y (Probe.joinAt k z)

theorem response_meas (k : ℕ) (hy : Measurable y) (g : G) :
    Measurable (response k y g) :=
  measurable_const.smul (hy.comp (join_meas k))

omit [Group G] [MulAction G Y] [MeasurableSMul₂ G Y] in
theorem law_pull (hL : MeasurePreserving L p q) (k : ℕ)
    {f : (Fin k → G) × (ℕ → G) → Y} (hf : Measurable f) :
    (law (iid q) hf).comap (packet L k) (packet_meas hL.measurable k) =
    law (iid p) (hf.comp ((packet_meas hL.measurable k).prodMap (steps_law hL).measurable)) := by
  ext1 a
  rw [Kernel.comap_apply,law_apply,law_apply]
  have hm : Measurable fun w => f (packet L k a,w) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [← (steps_law hL).map_eq,Measure.map_map hm (steps_law hL).measurable]
  rfl

theorem word_joint (p : Measure A) [IsProbabilityMeasure p] (k : ℕ)
    {f : (Fin k → A) × (ℕ → A) → Y} (hf : Measurable f) :
    front p k ⊗ₘ law (iid p) hf =
      ((iid p).prod (iid p)).map (fun z => (takeWord k z.1,f (takeWord k z.1,z.2))) := by
  rw [law_joint]
  have he : (front p k).prod (iid p) =
      ((iid p).prod (iid p)).map (Prod.map (takeWord k) id) := by
    rw [← Measure.map_prod_map _ _ (measurable_takeWord _) measurable_id,Measure.map_id]
  rw [he,Measure.map_map (measurable_fst.prodMk hf) ((measurable_takeWord _).prodMap measurable_id)]
  rfl

end Branch

section Rows

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Group G] [MulAction G Y] [MeasurableSMul₂ G Y] {v : (ℕ → A) → Y}
/-- The original experiment records the raw letters. Given their
step images the response is governed by a common kernel. -/
theorem raw_row (hL : MeasurePreserving L p q) (hv : Measurable v)
    (hy : Measurable y) (he : ∀ᵐ w ∂iid p, v w = y (steps L w)) (k : ℕ) (g : G) :
    row p G hv k g = front p k ⊗ₘ
      (law (iid q) (response_meas k hy g)).comap (packet L k) (packet_meas hL.measurable k) := by
  rw [row,law_apply,law_pull hL k,word_joint]
  have hm : Measurable (fun w => (takeWord k w,g • v w)) :=
    (measurable_takeWord _).prodMk (measurable_const.smul hv)
  have hs := Probe.splice_law p k
  change (iid p).map (fun w => (takeWord k w,g • v w)) = _
  conv_lhs => rw [← hs.map_eq,Measure.map_map hm hs.measurable]
  apply Measure.map_congr
  filter_upwards [hs.quasiMeasurePreserving.ae he] with z hz
  change (takeWord k (Probe.splice k z),g • v (Probe.splice k z)) =
    (takeWord k z.1,g • y (Probe.joinAt k (packet L k (takeWord k z.1),steps L z.2)))
  rw [keep,hz,join_steps]

theorem step_row (q : Measure G) [IsProbabilityMeasure q] (hy : Measurable y) (k : ℕ) (g : G) :
    row q G hy k g = front q k ⊗ₘ law (iid q) (response_meas k hy g) := by
  rw [raw_row (MeasurePreserving.id q) hy hy (ae_of_all _ fun _ => rfl)]
  have h (K : Kernel (Fin k → G) Y) :
      K.comap (packet id k) (packet_meas measurable_id k) = K := by
    ext1 a
    rw [Kernel.comap_apply]
    rfl
  rw [h]

end Rows

section Redraw

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Group G] [MulAction G Y] [MeasurableSMul₂ G Y] {v : (ℕ → A) → Y}
variable [StandardBorelSpace A] [Nonempty A] {k : ℕ}
/-- Fill in the original prefix from its step image, ignoring the
proposed product and the observed value. -/
def redraw (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (k : ℕ) :
    Kernel ((Fin k → G) × Y) (Fin k → A) :=
  (posterior (front p k) (packet L k) id).comap Prod.fst measurable_fst

instance (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (k : ℕ) :
    IsMarkovKernel (redraw (Y := Y) p L k) := by
  unfold redraw
  infer_instance

def restore (z : ((Fin k → G) × Y) × (Fin k → A)) := (z.2,z.1.2)

omit [Group G] [MulAction G Y] [MeasurableSMul₂ G Y] [StandardBorelSpace A] [Nonempty A] in
theorem restore_meas : Measurable (restore (A := A) (G := G) (Y := Y) (k := k)) :=
  measurable_snd.prodMk measurable_fst.snd

theorem simulate (hL : MeasurePreserving L p q) (hv : Measurable v)
    (hy : Measurable y) (he : ∀ᵐ w ∂iid p, v w = y (steps L w)) (k : ℕ) (g : G) :
    row p G hv k g = (row q G hy k g ⊗ₘ redraw p L k).map restore := by
  have ht := extend_by_input (front p k) (packet_meas hL.measurable k)
    (law (iid q) (response_meas k hy g))
  rw [(front_law hL k).map_eq] at ht
  rw [raw_row hL hv hy he,step_row,redraw,← ht,
    Measure.map_map restore_meas
      (show Measurable (fun a : (Fin k → A) × Y => ((packet L k a.1,a.2),a.1)) from
        (((packet_meas hL.measurable k).comp measurable_fst).prodMk measurable_snd |>.prodMk
          measurable_fst))]
  exact Measure.map_id.symm

end Redraw

end LocalTest.Masked.Descent
end
