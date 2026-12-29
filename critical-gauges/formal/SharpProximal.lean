import SharpTwins

/-!
## The paired leaf for a proximal representation

All action and transfer data are evaluated at the same input coordinate.
The product orders are both treated by a forward martingale argument,
with the direction of the shift chosen accordingly.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape

universe u v w

variable {D : Type v} {U : Type w} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
   {X V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
   [FiniteDimensional ℝ V] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
   [Nontrivial X] [FiniteDimensional ℝ X]
   [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
   {d : D → U} {T : U → V →L[ℝ] V} {P : U → X →L[ℝ] X}
   {r C : ℝ}

theorem proximal_leaf (ref : References.{u,v,w} ν) (pr : 0 < r)
    (m : Measurable (P ∘ d)) (moment : MatrixMoment ν (P ∘ d)) (sip : SIP ν (P ∘ d))
    (compare : ∀ l : List U, |logOp P l - r * logOp T l| ≤ C) :
    ∃ B B', Twins ν d T B B' := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : MeasurableSpace (X →L[ℝ] ℝ) := borel _
  letI : BorelSpace (X →L[ℝ] ℝ) := ⟨rfl⟩
  letI : MeasurableSpace (Covec X →L[ℝ] Covec X) := borel _
  letI : BorelSpace (Covec X →L[ℝ] Covec X) := ⟨rfl⟩
  letI : MeasurableSpace (Covec X →L[ℝ] ℝ) := borel _
  letI : BorelSpace (Covec X →L[ℝ] ℝ) := ⟨rfl⟩
  obtain ⟨x,f,pair⟩ := ref.directions X (P ∘ d) m moment sip
  obtain ⟨ψ,φ,a,b,K,L,left,right⟩ := ref.centering X (P ∘ d) m moment sip r pr
  obtain ⟨M,N,rx,rf⟩ := ref.angles X (P ∘ d) m moment sip x f pair
  have p : NaturalPair ν d P x f :=
    ⟨m,pair.past_line,pair.future_dual,pair.unit,pair.norm,pair.forward,pair.backward⟩
  let current : (ℤ → D) → D := fun ω => ω 0
  obtain ⟨z,tz,dz,ez⟩ := Origin.tree (read := d) (d := current)
    p.left (forward ν) (new_left ν) m moment left (p.forward_regular rx rf) pr compare
  have mt : Measurable ((transpose ∘ P) ∘ d) := continuous_transpose.measurable.comp m
  obtain ⟨y,ty,dy,ey⟩ := Origin.tree (read := d) (d := current)
    p.right (backward ν) (new_right ν) mt moment.transpose right
      (p.backward_regular rx rf) pr (dual_compare compare)
  obtain ⟨e,matchings⟩ := p.paired rx rf pr left right dz dy ez ey
  subst b
  exact ⟨{(a,z)},{(a,y)},tz,ty,matchings.singleton a⟩

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
