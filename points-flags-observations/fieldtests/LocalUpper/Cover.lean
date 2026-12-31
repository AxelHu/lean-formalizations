import LocalUpper.Return

/-! # An anisotropic enclosure on each good section -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalUpper
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood Mesh

section Covers

open Shorten
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {t g α δ η : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B : Form d (Ξ × A)}

theorem boxes_often (hR : Measurable R) (ht : Ergodic (walk R) (ν.prod (iid p)))
    (hf : Measurable f) (hv : Measurable v) (hX : BorelFrame X)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z)
    (hi : ∀ i, Integrable (cost B i) (ν.prod (iid p)))
    (hc : ∀ i, (∫ z, cost B i z ∂ν.prod (iid p)) = -c i)
    (hg : 0 < g) (hc' : Gaps c g) (hη : 0 < η) (t : ℝ) :
    ∀ᵐ a ∂ν, ∃ G : ℕ → Set (ℕ → A),
      (∀ᵐ w ∂iid p, Frequent fun n ↦ w ∈ G n) ∧
      ∀ᶠ n in atTop, MeasurableSet (G n) ∧
        Enclosed c t (slackRate d η) n v f (takeWord n) (Prod.snd ⁻¹' G n) a := by
  let δ := slackRate d η
  have hδ : 0 < δ := (Mesh.room _ hη).1
  obtain ⟨β,hb,_,hr⟩ := Shorten.room c hδ
  obtain ⟨α,hα,ha⟩ := exists_between (show 0 < min (δ/8) (g/3) by positivity)
  have hs : 4*α ≤ δ/2 := by linarith only [(lt_min_iff.mp ha).1]
  have ht' : 3*α < g := by linarith only [(lt_min_iff.mp ha).2]
  filter_upwards [models hR ht hf hv hX he hi hc hα] with a ha'
  obtain ⟨D,G,hG,hg',hD⟩ := ha'
  refine ⟨G,hg',?_⟩
  have ht₁ := Triangles.absorb 2 zero_lt_one (show 3*α < 4*α by linarith only [hα])
  filter_upwards [diam_bound d ht',ht₁] with n hn hn'
  rw [one_mul] at hn'
  have hβ : (1-β)*n ≤ (n:ℝ) := by
    have : 0 ≤ β := hb.le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ this)
  exact ⟨hG n,Shorten.enclose (D n) hc' (le_refl n) hn
    (Shorten.compare hα hs hr (le_refl n) hβ hn') (hD n) t⟩

end Covers

end LocalUpper
end
