import SharpLeaf
import SharpDrift

/-!
## The angle transfer on the two-sided space

With unit representatives there is an exact identity in a single step.
After centering, the difference of the forward and reversed increments is
a square-integrable coboundary. No sum estimate in probability is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem angle_step {A : X →L[ℝ] X} {v w : X} {g j : Covec X}
    (a : ‖w‖ = 1) (b : ‖g‖ = 1) (p : 0 < |g v|) (q : 0 < |j w|)
    (left : ∃ c : ℝ, c ≠ 0 ∧ A v = c • w)
    (right : ∃ c : ℝ, c ≠ 0 ∧ j.comp A = c • g) :
    Real.log ‖A v‖ - Real.log ‖transpose A j‖ =
      Real.log |g v| - Real.log |j w| := by
  obtain ⟨c,nc,hc⟩ := left
  obtain ⟨d,nd,hd⟩ := right
  change transpose A j = d • g at hd
  have e : ‖A v‖ * |j w| = ‖transpose A j‖ * |g v| := by
    calc
      _ = |j (A v)| := by rw [hc,norm_smul,a,mul_one,Real.norm_eq_abs,map_smul,
        smul_eq_mul,abs_mul]
      _ = |transpose A j v| := rfl
      _ = _ := by rw [hd,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,norm_smul,b,
        mul_one,Real.norm_eq_abs]
  have u : ‖A v‖ ≠ 0 := by rw [hc,norm_smul,a,mul_one]; exact norm_ne_zero_iff.mpr nc
  have t : ‖transpose A j‖ ≠ 0 := by rw [hd,norm_smul,b,mul_one]; exact norm_ne_zero_iff.mpr nd
  have eq := congrArg Real.log e
  rw [Real.log_mul u q.ne',Real.log_mul t p.ne'] at eq
  linarith

variable {D U : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    [MeasurableSpace X] [MeasurableSpace (X →L[ℝ] X)] [MeasurableSpace (X →L[ℝ] ℝ)]
    {d : D → U} {P : U → X →L[ℝ] X}
    {x : (ℤ → D) → X} {f : (ℤ → D) → Covec X}

theorem NaturalPair.log_gap (h : NaturalPair ν d P x f)
    (pos : ∀ᵐ ω ∂Law ν, 0 < |f ω (x ω)|) :
    ∀ᵐ ω ∂Law ν,
      Real.log ‖P (now d ω) (x ω)‖ - Real.log ‖transpose (P (now d ω)) (f (shift ω))‖ =
      Real.log |f ω (x ω)| - Real.log |f (shift ω) (x (shift ω))| := by
  have t := (shift_law ν).quasiMeasurePreserving
  filter_upwards [h.unit,t.ae h.norm,pos,t.ae pos,h.forward,h.backward]
    with ω b a p q l r
  exact angle_step a b p q l r

variable [FiniteDimensional ℝ X] [BorelSpace X]
    [BorelSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] ℝ)]
    {M N r a b K L : ℝ} {ψ : X → ℝ} {φ : Covec X → ℝ}
    {z y : Lp ℝ 2 (Law ν)}

theorem NaturalPair.paired (h : NaturalPair ν d P x f)
    (rx : Regular (Law ν) x M) (rf : Regular (Law ν) f N)
    (pr : 0 < r) (bx : Bias ν (P ∘ d) ψ r a K)
    (bf : Bias ν (transpose ∘ (P ∘ d)) φ r b L)
    (tz : Tick past shift z) (ty : Tick future shift.symm y)
    (ez : ∀ᵐ ω ∂Law ν, r * (a + z ω) =
      Real.log ‖P (now d ω) (x ω)‖ + ψ (x (shift ω)) - ψ (x ω))
    (ey : ∀ᵐ ω ∂Law ν, r * (b + y ω) =
      Real.log ‖transpose (P (now d ω)) (backLine f ω)‖ +
        φ (backLine f (shift.symm ω)) - φ (backLine f ω)) :
    a = b ∧ Mirrors (shift_law ν) past future z y := by
  obtain ⟨nz,lp⟩ := h.angle rx rf
  have mx := h.past_line.mono (Tape.forward ν).le le_rfl
  have px : MemLp (fun ω => ψ (x ω)) 2 (Law ν) :=
    MemLp.of_bound (bx.measurable.comp mx).aestronglyMeasurable K
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact bx.bound _)
  have pf : MemLp (fun ω => φ (f ω)) 2 (Law ν) :=
    MemLp.of_bound (bf.measurable.comp h.left.dual).aestronglyMeasurable L
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact bf.bound _)
  apply mirrors_of_transfer (shift_law ν) tz ty (((px.add pf).sub lp).const_mul r⁻¹)
  filter_upwards [h.log_gap nz,ez,ey] with ω gap left right
  simp only [backLine,Function.comp_apply,MeasurableEquiv.apply_symm_apply] at right
  simp only [Pi.sub_apply,Pi.add_apply]
  apply mul_left_cancel₀ pr.ne'
  rw [mul_sub,mul_sub r (r⁻¹ * _),mul_inv_cancel_left₀ pr.ne',mul_inv_cancel_left₀ pr.ne']
  linarith only [gap,left,right]

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
