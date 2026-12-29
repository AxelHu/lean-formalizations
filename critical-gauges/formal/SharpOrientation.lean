import SharpMatch

/-!
## Orientation invariance of the sharp constant

The convex hulls live in separate finite spans in L². Each point in one
hull has a matched point of the same norm in the other. This also covers
degenerate hulls and repeated or linearly dependent active vectors.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} {h : MeasurePreserving θ μ μ} {H G : Past Ω}
    [Fintype J] {a : K → J → ℝ} {L : J → ℝ} {B C : J → Set (ℝ × Lp ℝ 2 μ)}

theorem match_hull (m : ∀ j, Matched h H G (B j) (C j))
    (x : jointSpan B) (hx : x ∈ convexHull ℝ (vectors a (lifted B) L)) :
    ∃ y : jointSpan C, y ∈ convexHull ℝ (vectors a (lifted C) L) ∧
      Mirrors h H G x.val y.val := by
  let V := vectors a (lifted B) L
  let W := vectors a (lifted C) L
  let R : Set (jointSpan B) :=
    {u | ∃ y : jointSpan C, y ∈ convexHull ℝ W ∧ Mirrors h H G u.val y.val}
  have sub : V ⊆ R := by
    intro u hu
    obtain ⟨v,hv,p⟩ := match_vectors m u hu
    exact ⟨v,subset_convexHull ℝ W hv,p⟩
  have conv : Convex ℝ R := by
    rintro u ⟨v,hv,p⟩ w ⟨z,hz,q⟩ i j hi hj e
    exact ⟨i • v + j • z, convex_convexHull ℝ W hv hz hi hj e,(p.smul i).add (q.smul j)⟩
  exact convexHull_min sub conv hx

private theorem distance_zero {E : Type*} [NormedAddCommGroup E] (x : E) :
    dist 0 x = ‖x‖ := by simp

theorem match_radius_le (tie : Critical a (lifted B) L)
    (m : ∀ j, Matched h H G (B j) (C j)) (left : PastAction μ θ H)
    (right : PastAction μ θ.symm G) :
    radius (vectors a (lifted C) L) ≤ radius (vectors a (lifted B) L) := by
  unfold radius
  apply (Metric.le_infDist (tie.nonempty.mono (subset_convexHull ℝ _))).mpr
  intro x hx
  obtain ⟨y,hy,r⟩ := match_hull m x hx
  have e : ‖x‖ = ‖y‖ := r.norm left right
  exact (Metric.infDist_le_dist_of_mem hy).trans_eq
    ((distance_zero y).trans (e.symm.trans (distance_zero x).symm))

theorem match_radius (tie : Critical a (lifted B) L)
    (m : ∀ j, Matched h H G (B j) (C j)) (left : PastAction μ θ H)
    (right : PastAction μ θ.symm G) :
    radius (vectors a (lifted C) L) = radius (vectors a (lifted B) L) :=
  le_antisymm (match_radius_le tie m left right)
    (match_radius_le (tie.matched m) (fun j => (m j).reverse right.ergodic.toMeasurePreserving)
      right left)

theorem match_value [Fintype K] [Nonempty K] {c : ℝ}
    (tie : Critical a (lifted B) (fun j => c*L j))
    (m : ∀ j, Matched h H G (B j) (C j)) (left : PastAction μ θ H)
    (right : PastAction μ θ.symm G) :
    jointValue a C L c = jointValue a B L c := by
  have e := match_radius tie m left right
  unfold jointValue coefficient
  exact congrArg (fun t => t / Real.sqrt c / Real.log 2) e

end FlagRecovery.Barrier.Passage.Sharp
end
