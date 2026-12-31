import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set Metric MvPolynomial
open scoped Topology

/-! Compactness of a parameter family gives a positive mass bound even
if the chart is defined only on an open set and the law is singular. -/

variable {A Ω : Type*} [TopologicalSpace A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem support_bound {s : Set A} (hs : IsCompact s)
    (D : Set (A × Ω)) (g f : A × Ω → ℝ)
    (hw : ∀ a ∈ s, ∃ y ∈ μ.support,
      D ∈ 𝓝 (a, y) ∧ ContinuousAt g (a, y) ∧ ContinuousAt f (a, y) ∧
      0 < f (a, y)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s,
      δ ≤ μ.real {y | (a, y) ∈ D ∧ g (a, y) ≤ K ∧ δ ≤ f (a, y)} := by
  let I := {p : ℝ × ℝ // 1 ≤ p.1 ∧ 0 < p.2}
  let good (p : I) (a : A) :=
    {y | (a, y) ∈ D ∧ g (a, y) ≤ p.val.1 ∧ p.val.2 ≤ f (a, y)}
  let U (p : I) := interior {a | p.val.2 ≤ μ.real (good p a)}
  letI : Nonempty I := ⟨⟨(1,1), le_rfl, zero_lt_one⟩⟩
  have cover : s ⊆ ⋃ p, U p := by
    intro a ha
    obtain ⟨y, hy, hD, hg, hf, hpos⟩ := hw a ha
    let K := max 1 (g (a,y) + 1)
    obtain ⟨r, hr, hsmall⟩ := exists_between hpos
    have hbig : g (a,y) < K := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have ev : ∀ᶠ q in 𝓝 (a,y), q ∈ D ∧ g q < K ∧ r < f q :=
      (show ∀ᶠ q in 𝓝 (a,y), q ∈ D from hD).and
        ((hg.eventually (gt_mem_nhds hbig)).and (hf.eventually (lt_mem_nhds hsmall)))
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ev
    have hvp : 0 < μ.real v :=
      ENNReal.toReal_pos (((Measure.mem_support_iff_forall y).mp hy v hv).ne')
        (measure_ne_top μ v)
    let p : I := ⟨(K,min r (μ.real v)), le_max_left _ _, lt_min hr hvp⟩
    refine Set.mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset hu ?_
    intro b hb
    change min r (μ.real v) ≤ μ.real (good p b)
    refine (min_le_right _ _).trans (measureReal_mono ?_)
    intro z hz
    have h := huv (show (b,z) ∈ u ×ˢ v from ⟨hb,hz⟩)
    exact ⟨h.1, h.2.1.le, (min_le_left _ _).trans h.2.2.le⟩
  have mon (p q : I) (h₁ : p.val.1 ≤ q.val.1) (h₂ : q.val.2 ≤ p.val.2) :
      U p ⊆ U q := by
    apply interior_mono
    intro a ha
    refine (h₂.trans ha).trans (measureReal_mono ?_)
    intro y hy
    exact ⟨hy.1, hy.2.1.trans h₁, h₂.trans hy.2.2⟩
  have dir : Directed (· ⊆ ·) U := by
    intro p q
    let r : I := ⟨(max p.val.1 q.val.1, min p.val.2 q.val.2),
      p.property.1.trans (le_max_left _ _), lt_min p.property.2 q.property.2⟩
    exact ⟨r, mon p r (le_max_left _ _) (min_le_left _ _),
      mon q r (le_max_right _ _) (min_le_right _ _)⟩
  obtain ⟨p, hp⟩ := hs.elim_directed_cover U (fun _ => isOpen_interior) cover dir
  exact ⟨p.val.1, p.property.1, p.val.2, p.property.2, fun a ha =>
    (show a ∈ {b | p.val.2 ≤ μ.real (good p b)} from interior_subset (hp ha))⟩

end FlagRecovery.Smooth
