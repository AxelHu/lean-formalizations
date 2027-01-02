import FJRegular
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Asymptotics.TVS

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FlatJets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {U : Set E} {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
open Asymptotics

/-- A scaled chord has both endpoints in the tested part of the set. -/
def Chord (B : Set E) (x v : E) : Prop :=
  ∃ (y z : ℕ → E) (c : ℕ → ℝ), (∀ j, y j ∈ B) ∧ (∀ j, z j ∈ B) ∧
    Tendsto y atTop (𝓝 x) ∧ Tendsto z atTop (𝓝 x) ∧
    Tendsto (fun j => c j • (y j - z j)) atTop (𝓝 v)

omit [MeasurableSpace E] [FiniteDimensional ℝ F] in
lemma Chord.kill {B : Set E} {x v : E} {f : E → F} {A : E →L[ℝ] F}
    (h : Chord B x v) (hd : HasStrictFDerivAt f A x) (hf : ∀ y ∈ B, f y = 0) :
    A v = 0 := by
  obtain ⟨y, z, c, hy, hz, hty, htz, ht⟩ := h
  have ho := (hasStrictFDerivAt_iff_isLittleOTVS.mp hd).comp_tendsto
    (hty.prodMk_nhds htz)
  have he : (fun j => -(A (c j • (y j - z j)))) =o[ℝ; atTop] (1 : ℕ → ℝ) := by
    have hs := (ho.smul_left c).trans_isBigOTVS (ht.isBigOTVS_one ℝ)
    simpa only [Function.comp_apply, hf _ (hy _), hf _ (hz _), sub_zero, zero_sub,
      smul_neg, map_smul] using hs
  exact neg_eq_zero.mp (tendsto_nhds_unique ((A.continuous.continuousAt.tendsto.comp ht).neg)
    (isLittleOTVS_one.mp he))

/-- The geometric assumption is required just for intersections of an open
    set with a closed set, and on each test outside a possibly different
    null set. The scaled chords may use different subsequences. -/
def HasChords (μ : Measure E) (U : Set E) : Prop :=
  ∀ B ⊆ U, IsOpen (U \ B) → ∀ᵐ x ∂μ, x ∈ B →
    Dense (Submodule.span ℝ {v | Chord B x v} : Set E)

theorem HasChords.regular (h : HasChords μ U) (hu : IsOpen U) : RegularNull μ U := by
  intro f hf
  let B := {x ∈ U | f x = 0}
  have hO : IsOpen (U \ B) := by
    have hEq : U \ B = U ∩ f ⁻¹' ({0}ᶜ : Set ℝ) := by
      ext x
      simp [B]
    rw [hEq]
    exact hf.continuousOn.isOpen_inter_preimage hu isClosed_singleton.isOpen_compl
  filter_upwards [h B (fun _ hB => hB.1) hO] with x hx
  intro hxU hz
  apply ContinuousLinearMap.ext_on (hx ⟨hxU, hz⟩)
  intro v hv
  exact Chord.kill hv ((hf.contDiffAt (hu.mem_nhds hxU)).hasStrictFDerivAt (by simp))
    (fun _ hB => hB.2)

end FlatJets
