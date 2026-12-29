import SharpInnovation
import SharpMarginals

/-!
## Construction of a scalar leaf

The increase of log norm along the stationary line, after a projective
transfer, is the realized martingale difference plus its drift. All
integer times follow by iteration.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

universe u

variable {Ω D U : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    {X V : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
    {H : Past Ω} {θ : Ω ≃ᵐ Ω} {d : Ω → D} {read : D → U}
    {T : U → V →L[ℝ] V} {P : U → X →L[ℝ] X} {x : Ω → X} {f : Ω → Covec X}
    {ψ : X → ℝ} {r a K C M : ℝ}

theorem Origin.tree
    (h : Origin μ θ H (read ∘ d) P x f)
    (act : PastAction μ θ H) (fresh : Innovation μ ν θ H d)
    (m : Measurable (P ∘ read)) (moment : MatrixMoment ν (P ∘ read))
    (bias : Bias ν (P ∘ read) ψ r a K) (reg : Marginals μ x f M)
    (pr : 0 < r) (compare : ∀ w, |logOp P w - r * logOp T w| ≤ C) :
    ∃ z : Lp ℝ 2 μ, ScalarTree μ θ H (stream θ (read ∘ d)) T {(a,z)} ∧ Tick H θ z ∧
      ∀ᵐ ω ∂μ, r * (a + z ω) = Real.log ‖P (read (d ω)) (x ω)‖ + ψ (x (θ ω)) - ψ (x ω) := by
  obtain ⟨z,diff,eval⟩ := bias.tick m moment act fresh h.line h.norm
  have one : ∀ᵐ ω ∂μ, r * (a + z ω) =
      Real.log ‖P (read (d ω)) (x ω)‖ + ψ (x (θ ω)) - ψ (x ω) := by
    filter_upwards [eval,h.forward] with ω e step
    obtain ⟨c,nz,move⟩ := step
    have corr : ψ (P (read (d ω)) (x ω)) = ψ (x (θ ω)) :=
      (congrArg ψ move).trans (bias.projective c nz _)
    rw [e,score,Function.comp_apply,corr]
    rw [← add_sub_assoc,add_comm a,add_sub_cancel_right,mul_inv_cancel_left₀ pr.ne']
  refine ⟨z,?_,diff,one⟩
  refine ScalarTree.factor (ψ := fun ω i => ψ (x (θ^[i] ω))) (K := K)
    (h.stationary act) reg.avoids reg.bound pr compare diff ?_ ?_
  · refine ae_all_iff.mpr fun i => ?_
    simp only [along,stream,Function.comp_apply,Function.iterate_succ_apply']
    exact (act.ergodic.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae one
  · exact Eventually.of_forall fun _ _ => bias.bound _

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
    [Nontrivial V] [FiniteDimensional ℝ V] in
theorem dual_compare {T : U → V →L[ℝ] V} {P : U → X →L[ℝ] X}
    (compare : ∀ w, |logOp P w - r * logOp T w| ≤ C) (u : List U) :
    |logOp (transpose ∘ P) u - r * logOp (transpose ∘ T) u| ≤ C := by
  have eq (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (A : U → Z →L[ℝ] Z) : logOp (transpose ∘ A) u = logOp A u.reverse := by
    have e := transpose_prod A u.reverse
    rw [List.reverse_reverse] at e
    rw [logOp,logOp,height,height,e,transpose_norm]
  rw [eq _ P,eq _ T]
  exact compare _

end FlagRecovery.Barrier.Passage.Sharp
end
