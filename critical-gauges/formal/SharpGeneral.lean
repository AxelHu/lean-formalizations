import SharpReentry

/-!
## Simultaneous sharp test for either order

No quotient, flag, score, comparison constant, or stationary line occurs
in the premises. All of them are produced from the one-matrix literature
input and the two probabilistic principles. The limiting assertions concern
the original iid letter law, not an auxiliary coupling.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

universe u v w
variable {I : Type v} {J : Type w} {K : Type*} [Fintype J] [Fintype K] [Nonempty K]
  {V : J → Type u} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {a : K → J → ℝ} {L : J → ℝ} {κ : ℝ}

theorem reverse_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : I → X →L[ℝ] X) (u : List I) :
    ‖prodOp (transpose ∘ A) u‖ = ‖prodOp A u.reverse‖ := by
  have e := transpose_prod A u.reverse
  rw [List.reverse_reverse] at e
  rw [e,transpose_norm]

theorem reverse_cost (T : ∀ j, I → V j →L[ℝ] V j) (a : K → J → ℝ) (u : List I) :
    binaryCost (dualFamily T) a u = binaryCost T a u.reverse := by
  simp only [binaryCost,jointCost,logOp,height,dualFamily,reverse_norm]

variable [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p] {m : I → ℝ}
  [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]

structure BothOrders (p : Measure I) [IsProbabilityMeasure p]
    (T : ∀ j, I → V j →L[ℝ] V j) (a : K → J → ℝ) (L : J → ℝ) (κ : ℝ) : Prop where
  formula : Formula (onSupport p) (restricted p T) a L κ
  direct : Simultaneous p T a κ
  dual : Simultaneous p (dualFamily T) a κ
  reverse : ∀ᵐ x ∂iid p, liminf
    (fun n => ((binaryCost T a (readWord x n).reverse / iteratedScale n : ℝ) : EReal)) atTop =
      ((-κ : ℝ) : EReal)

theorem general_joint (hp : ∀ j, Continuous (T j))
    (sq : Second p T m) (zero : AtZero p T a L)
    (ref : References.{u,v,v} (iid (onSupport p)))
    (principles : Principles (Tape.spaceLaw (onSupport p))) :
    ∃ κ, BothOrders p T a L κ := by
  have ct : ∀ j, Continuous (restricted p T j) := fun j => (hp j).comp continuous_subtype_val
  obtain ⟨κ,f,h,h'⟩ := full_joint (support_full p) ct sq.restrict zero.restrict ref principles
  have left := h.extend hp sq.inj
  have right : Simultaneous p (dualFamily T) a κ :=
    Simultaneous.extend (T := dualFamily T) h' (fun j => continuous_transpose.comp (hp j))
      sq.dual.inj
  exact ⟨κ,f,left,right,by simpa only [reverse_cost] using right.exact_value⟩

end FlagRecovery.Barrier.Passage.Sharp
end
