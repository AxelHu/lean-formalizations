import SharpMirrors

/-!
## Identification of the two scalar drifts

One integrates a coboundary at time zero. There is no prior assertion
that the drift of the transpose process agrees with the forward drift.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω ≃ᵐ Ω}
    {H G : Past Ω} {x y : Lp ℝ 2 μ}

theorem Tick.mean (t : Tick H θ x) : (∫ ω, x ω ∂μ) = 0 := by
  obtain ⟨f,_,eq,zero⟩ := t
  exact (integral_congr_ae eq.symm).trans (by simpa using zero Set.univ MeasurableSet.univ)

variable [IsProbabilityMeasure μ]

theorem Tick.offset (t : Tick H θ x) (a : ℝ) : (∫ ω, a + x ω ∂μ) = a := by
  rw [integral_add (integrable_const _) ((Lp.memLp x).integrable (by norm_num)),t.mean]
  simp

theorem mirrors_of_transfer (h : MeasurePreserving θ μ μ)
    (l : Tick H θ x) (r : Tick G θ.symm y)
    {a b : ℝ} {f : Ω → ℝ} (sq : MemLp f 2 μ)
    (eq : ∀ᵐ ω ∂μ, (a + x ω) - (b + y ω) = f (θ ω) - f ω) :
    a = b ∧ Mirrors h H G x y := by
  have drift : a = b := by
    have e := integral_congr_ae eq
    have ifn := sq.integrable (by norm_num)
    have ix : Integrable (fun ω => a + x ω) μ := (integrable_const (μ := μ) a).add ((Lp.memLp x).integrable (by norm_num))
    have iy : Integrable (fun ω => b + y ω) μ := (integrable_const (μ := μ) b).add ((Lp.memLp y).integrable (by norm_num))
    have iθ : Integrable (fun ω => f (θ ω)) μ := h.integrable_comp_of_integrable ifn
    rw [integral_sub ix iy,integral_sub iθ ifn] at e
    change (∫ ω, a + x ω ∂μ) - (∫ ω, b + y ω ∂μ) =
      (∫ ω, f (θ ω) ∂μ) - (∫ ω, f ω ∂μ) at e
    rw [l.offset,r.offset,h.integral_comp' f,sub_self] at e
    exact sub_eq_zero.mp e
  refine ⟨drift,l,r,sq.toLp f,?_⟩
  apply Lp.ext
  filter_upwards [eq,Lp.coeFn_sub x y,Lp.coeFn_sub (moved h 1 (sq.toLp f)) (sq.toLp f),
    moved_ae h 1 (sq.toLp f),sq.coeFn_toLp,h.quasiMeasurePreserving.ae_eq sq.coeFn_toLp]
    with ω e hx hf step val vf
  change sq.toLp f (θ ω) = f (θ ω) at vf
  change moved h 1 (sq.toLp f) ω = sq.toLp f (θ ω) at step
  rw [hx,hf,Pi.sub_apply,Pi.sub_apply,step,val,vf]
  linarith

end FlagRecovery.Barrier.Passage.Sharp
end
