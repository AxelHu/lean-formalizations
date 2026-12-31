import Paired.Coupling
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Pullbacks of homogeneous observations -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Probe

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev UnitProbe (V : Type*) [NormedAddCommGroup V] := {v : V // ‖v‖ = 1}

def unit (v : V) (hv : v ≠ 0) : UnitProbe V :=
  ⟨‖v‖⁻¹ • v,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

lemma compact_probes [FiniteDimensional ℝ V] : CompactSpace (UnitProbe V) := by
  haveI := FiniteDimensional.proper ℝ V
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:V) 1

lemma have_probe [Nontrivial V] : Nonempty (UnitProbe V) := by
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  exact ⟨unit v hv⟩

variable {X : Type*} [MeasurableSpace X]
    [MeasurableSpace V] {R : V × X → ℝ}

/-- The scalar observation is homogeneous in the probe, even if the
underlying state was represented only up to sign. -/
structure Observation (R : V × X → ℝ) : Prop where
  meas : Measurable R
  nn : ∀ v x, 0 ≤ R (v,x)
  cont : ∀ x, Continuous (fun v ↦ R (v,x))
  scale : ∀ r v x, R ((r:ℝ) • v,x) = |r| * R (v,x)

def onUnit (R : V × X → ℝ) (u : UnitProbe V × X) := R (u.1.val,u.2)

lemma normalized_pull (h : Observation R) {B D : ℝ} {v : UnitProbe V} {y x : X} {z : V}
    (hz : z ≠ 0) (hi : 1 ≤ B*‖z‖) (hr : R (z,x) ≤ D * R (v.val,y)) :
    R ((unit z hz).val,x) ≤ B*D * R (v.val,y) := by
  have hp := norm_pos_iff.mpr hz
  have hb : 0 < B := pos_of_mul_pos_left (zero_lt_one.trans_le hi) hp.le
  change R (‖z‖⁻¹ • z,x) ≤ _
  rw [h.scale,abs_of_pos (inv_pos.mpr hp),mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hp).mpr hi)
    (h.nn _ _)).trans (mul_le_mul_of_nonneg_left hr hb.le)

end Probe

section Joint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {X : Type*} [MeasurableSpace X] {W : Type u} [MeasurableSpace W]
    {p : Measure W} {μ : Measure X} {Y : X → ℝ}
    {R : V × X → ℝ} {a C c d L : ℝ}

structure Motion (p : Measure W) (μ : Measure X) (Y : X → ℝ) (a C : ℝ) where
  step : W × X → X
  law : MeasurePreserving step (p.prod μ) μ
  input : ∀ x, Integrable (fun w ↦ Y (step (w,x))) p
  drift : ∀ x, (∫ w, Y (step (w,x)) ∂p) ≤ C + a*Y x

/-- No integrability of the two factors separately is needed. -/
structure Change (b : Motion p μ Y a C) (R : V × X → ℝ) where
  raw : V × W → V
  meas : Measurable raw
  invCost : W → ℝ
  normCost : W → ℝ
  guard : ∀ v w, ‖v‖ ≤ invCost w * ‖raw (v,w)‖
  read : ∀ v w x, R (raw (v,w),x) ≤ normCost w * R (v,b.step (w,x))
  size : W → ℝ
  big : ∀ w, 1 ≤ size w
  upper : ∀ w, invCost w * normCost w ≤ size w
  cost : Measurable size
  moment : ∃ s : ℝ, 0 < s ∧ Integrable (fun w ↦ size w ^ s) p

structure Joint (b : Motion p μ Y a C) (R : V × X → ℝ) (c d L : ℝ) where
  err : X → Set (W × X)
  event : ∀ x, MeasurableSet (err x)
  rare : ∀ x, Y x ≤ L → (p.prod μ).real (err x) ≤ c/8
  close : ∀ x z, z ∉ err x → ∀ v, ‖v‖ = 1 →
    R (v,b.step z) ≤ R (v,b.step (z.1,x)) + d

namespace Change
variable {b : Motion p μ Y a C} (h : Change b R)

omit [BorelSpace V] [NormedSpace ℝ V] in
lemma guard_unit (v : UnitProbe V) (w : W) : 1 ≤ h.invCost w * ‖h.raw (v.val,w)‖ :=
  v.property.symm.trans_le (h.guard v.val w)

omit [BorelSpace V] [NormedSpace ℝ V] in
lemma raw_ne (v : UnitProbe V) (w : W) : h.raw (v.val,w) ≠ 0 := by
  intro hz
  have hg := h.guard_unit v w
  norm_num [hz] at hg

def coupled [FiniteDimensional ℝ V] (obs : Observation R) (s : Joint b R c d L) :
    Coupled p μ (onUnit R) Y a C c d L where
  step := b.step
  law := b.law
  input := b.input
  drift := b.drift
  update vw := unit (h.raw (vw.1.val,vw.2)) (h.raw_ne _ _)
  upd := by
    letI := FiniteDimensional.proper ℝ V
    have hm : Measurable (fun t : UnitProbe V × W ↦ h.raw (t.1.val,t.2)) :=
      h.meas.comp (measurable_fst.subtype_coe.prodMk measurable_snd)
    exact (hm.norm.inv.smul hm).subtype_mk
  cost := h.size
  meas := h.cost
  one := h.big
  moment := h.moment
  pull v w x :=
    (normalized_pull obs (v := v) (h.raw_ne v w) (h.guard_unit v w) (h.read v.val w x)).trans
      (mul_le_mul_of_nonneg_right (h.upper w) (obs.nn _ _))
  err := s.err
  event := s.event
  rare := s.rare
  close x z hz v := s.close x z hz v.val v.property

end Change

end Joint

section Normalize

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {Y : X → ℝ}
    {R : V × X → ℝ} {a C : ℝ}
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ V] [Nontrivial V]
    {ι : Type*} {W : ι → Type u} [∀ i, MeasurableSpace (W i)]
    {p : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (p i)]

/-- The pullback and the synchronized approximation must use the same block. -/
theorem uniform (obs : Observation R) (s : Drift μ Y)
    (ha : a < 1) (hC : 0 ≤ C)
    (span : ∀ v : V, v ≠ 0 → ¬∀ᵐ x ∂μ, R (v,x) = 0)
    (blocks : ∀ c d L, 0 < c → c ≤ 1 → 0 < d → 0 ≤ L →
      ∃ i, ∃ b : Motion (p i) μ Y a C, Nonempty (Change b R) ∧ Nonempty (Joint b R c d L)) :
    Power μ (onUnit R) := by
  letI : CompactSpace (UnitProbe V) := compact_probes
  letI : Nonempty (UnitProbe V) := have_probe
  apply power_of_coupling (R := onUnit R) (p := p)
    (obs.meas.comp (measurable_fst.subtype_coe.prodMk measurable_snd))
    (fun j x ↦ obs.nn j.val x) (fun x ↦ (obs.cont x).comp continuous_subtype_val)
    (fun j ↦ span j.val (norm_ne_zero_iff.mp (j.property.trans_ne one_ne_zero))) s ha hC
  intro c d L hc hc' hd hL
  obtain ⟨i,b,⟨change⟩,⟨joint⟩⟩ := blocks c d L hc hc' hd hL
  exact ⟨i,⟨change.coupled obs joint⟩⟩

end Normalize

end Paired
end
