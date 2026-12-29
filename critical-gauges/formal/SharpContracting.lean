import SharpSimultaneous

/-!
## One contracting word with a genuine second moment

All hypotheses about the letter law are stated in binary logarithms.
The same coefficient controls the original and the reversed products.
No choice of spectral basis on the dual space is required from the user.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

universe u v
variable {I : Type v} {X : Type u} {ι : Type*}
  [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] [FiniteDimensional ℝ X]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T : I → X →L[ℝ] X} {A : I → (X →L[ℝ] X)ˣ} {m : I → ℝ}

structure OneBoth (b : Module.Basis ι ℝ X) (p : Measure I) [IsProbabilityMeasure p]
    (T : I → X →L[ℝ] X) (κ : ℝ) : Prop where
  direct : One b p T κ
  joint : BothOrders (V := fun _ : Unit => X) p (singletonMatrix T) singletonCost (fun _ => 0) κ
  reverse : ∀ᵐ x ∂iid p, liminf
    (fun n => ((Real.logb 2 ‖prodOp T (readWord x n).reverse‖ / iteratedScale n : ℝ) : EReal))
      atTop = ((-κ : ℝ) : EReal)
  reverse_norms : 0 < κ ↔ ∀ᵐ x ∂iid p, liminf
    (fun n => ENNReal.ofReal ‖prodOp T (readWord x n).reverse‖) atTop = 0

theorem general_one (b : Module.Basis ι ℝ X) (hp : Continuous T)
    (sq : Second (V := fun _ : Unit => X) p (singletonMatrix T) m)
    (zero : BinaryGrowth p T 0) (ref : References.{u,v,v} (iid (onSupport p)))
    (principles : Principles (Tape.spaceLaw (onSupport p))) :
    ∃ κ, OneBoth b p T κ := by
  have tie : AtZero (W := fun _ : Unit => X) p (singletonMatrix T) singletonCost (fun _ => 0) :=
    ⟨fun _ _ => zero_le_one,fun _ => by simpa only [mul_zero] using zero.natural,
      ⟨(),by simp [weight]⟩,fun _ => by simp [weight]⟩
  obtain ⟨κ,res⟩ := general_joint (fun _ => hp) sq tie ref principles
  haveI : Nonempty (Fin (Module.finrank ℝ (Covec X))) :=
    ⟨⟨0,Module.finrank_pos⟩⟩
  have rev := one (T := transpose ∘ T) (Module.finBasis ℝ (Covec X))
    (fun i => transpose_inj (sq.inj () i)) res.dual
  refine ⟨κ,one b (sq.inj ()) res.direct,res,?_,?_⟩
  · simpa [binaryCost,jointCost,singletonMatrix,singletonCost,logOp,height,Real.logb]
      using res.reverse
  · simpa only [normLower,reverse_norm] using rev.norms

/-- Theorem 1.1. OneBoth.direct includes both the norm and the
complexified spectral radius tests, allowing different witness lengths. -/
theorem one_contracting_word (b : Module.Basis ι ℝ X) (hp : Continuous A)
    (sq : Integrable (fun i => logSize (A i) ^ 2) p)
    (zero : BinaryGrowth p (fun i => (A i).val) 0)
    (ref : References.{u,v,v} (iid (onSupport p)))
    (principles : Principles (Tape.spaceLaw (onSupport p))) :
    ∃ κ, OneBoth b p (fun i => (A i).val) κ := by
  let family : ∀ _ : Unit, I → (X →L[ℝ] X)ˣ := fun _ => A
  have m : Integrable (maxSquare (V := fun _ : Unit => X) family) p := by
    simpa [maxSquare,family] using sq
  exact general_one b (Units.continuous_val.comp hp)
    (second_of_maxSquare (V := fun _ : Unit => X) (A := family) (fun _ => hp) m)
    zero ref principles

end FlagRecovery.Barrier.Passage.Sharp
end
