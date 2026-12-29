import SharpSizes

/-!
## The simultaneous test in the logarithmic units of the text

The tuple is a continuous GL-valued observation of a single iid letter.
The alphabet itself can be a product of general linear groups, equipped
with the given joint distribution. There is no marginal independence
assumption.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

universe u v w
variable {I : Type v} {X : Type*} [MeasurableSpace I] {p : Measure I} [IsProbabilityMeasure p]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def BinaryGrowth (p : Measure I) [IsProbabilityMeasure p] (T : I → X →L[ℝ] X) (l : ℝ) :=
  ∀ᵐ x ∂iid p, Tendsto
    (fun n : ℕ => Real.logb 2 ‖prodOp T (readWord x n)‖ / n) atTop (𝓝 l)

theorem BinaryGrowth.natural {T : I → X →L[ℝ] X} {l : ℝ} (g : BinaryGrowth p T l) :
    ∀ᵐ x ∂iid p, Tendsto (fun n : ℕ => logOp T (readWord x n) / n)
      atTop (𝓝 (Real.log 2 * l)) := by
  filter_upwards [g] with x hx
  refine (hx.const_mul (Real.log 2)).congr' (Eventually.of_forall fun n => ?_)
  rw [Real.logb,← mul_div_assoc,mul_div_cancel₀ _ ln_two.ne']
  rfl

variable {J : Type w} {K : Type*} [Fintype J] [Fintype K] [Nonempty K]
  {V : J → Type u} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {a : K → J → ℝ} {L : J → ℝ}

theorem zero_from_binary (weights : ∀ k j, 0 ≤ a k j) (growth : ∀ j, BinaryGrowth p (T j) (L j))
    (critical : univ.sup' univ_nonempty (weight a L) = 0) :
    AtZero p T a (fun j => Real.log 2 * L j) := by
  have e (k : K) : weight a (fun j => Real.log 2 * L j) k = Real.log 2 * weight a L k := by
    simp only [weight,Finset.mul_sum,mul_left_comm (a k _) (Real.log 2)]
  refine ⟨weights,fun j => (growth j).natural,?_,?_⟩
  · obtain ⟨k,_,ek⟩ := exists_mem_eq_sup' univ_nonempty (weight a L)
    exact ⟨k,by rw [e,← ek,critical,mul_zero]⟩
  · intro k
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos ln_two.le ((le_sup' (weight a L) (mem_univ k)).trans_eq
      critical)

variable [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I] [Nonempty J]
  [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  {A : ∀ j, I → (V j →L[ℝ] V j)ˣ}

/-- Theorem 1.2. The exact value, positivity test and zero alternative
are in BothOrders.direct. BothOrders.reverse is the actual reversed word.
BothOrders.formula records the active convex-hull formula. -/
theorem simultaneous_test (hp : ∀ j, Continuous (A j)) (sq : Integrable (maxSquare A) p)
    (weights : ∀ k j, 0 ≤ a k j) (growth : ∀ j, BinaryGrowth p (operators A j) (L j))
    (critical : univ.sup' univ_nonempty (weight a L) = 0)
    (ref : References.{u,v,v} (iid (onSupport p)))
    (principles : Principles (Tape.spaceLaw (onSupport p))) :
    ∃ κ, BothOrders p (operators A) a (fun j => Real.log 2 * L j) κ :=
  general_joint (fun j => Units.continuous_val.comp (hp j)) (second_of_maxSquare hp sq)
    (zero_from_binary weights growth critical) ref principles

end FlagRecovery.Barrier.Passage.Sharp
end
