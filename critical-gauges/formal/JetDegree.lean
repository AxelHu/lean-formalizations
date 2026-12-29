import JetClass

/-! Coordinate multiplication raises the derivative degree by at most
one. We use the statement later for actual multivariate polynomials. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets

structure Degree (n : ℕ) (f : Point → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  high : ∀ x, iteratedFDeriv ℝ (n+1) f x = 0

variable {f g : Point → ℝ} {m n : ℕ}

theorem Degree.mono (h : Degree m f) (le : m ≤ n) : Degree n f := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    refine ⟨ih.smooth,?_⟩
    intro x
    have e : iteratedFDeriv ℝ (n+1) f = 0 := funext ih.high
    apply norm_eq_zero.mp
    rw [← norm_fderiv_iteratedFDeriv,e]
    simp
    exact (@norm_zero (Point →L[ℝ] Tensor (n+1)) _)

theorem degree_const (c : ℝ) (n : ℕ) : Degree n (fun _ => c) := by
  refine ⟨contDiff_const,?_⟩
  intro x
  rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
  rfl

theorem Degree.add (hf : Degree n f) (hg : Degree n g) : Degree n (f+g) := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  intro x
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le (nat_lt (n+1)).le).contDiffAt
      (hg.smooth.of_le (nat_lt (n+1)).le).contDiffAt,hf.high,hg.high,add_zero]

theorem Degree.scale (hf : Degree n f) (c : ℝ) : Degree n (c • f) := by
  refine ⟨contDiff_const.smul hf.smooth,?_⟩
  intro x
  rw [iteratedFDeriv_const_smul_apply (hf.smooth.of_le (nat_lt (n+1)).le).contDiffAt,
    hf.high,smul_zero]

def along (v : Point) (f : Point → ℝ) := fun x => fderiv ℝ f x v

theorem along_eq (h : ContDiff ℝ ∞ f) (v x : Point) (u : Fin n → Point) :
    iteratedFDeriv ℝ n (along v f) x u =
      (iteratedFDeriv ℝ n (fderiv ℝ f) x u) v := by
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  change iteratedFDeriv ℝ n (ev ∘ fderiv ℝ f) x u = _
  rw [ev.iteratedFDeriv_comp_left (contDiff_infty_iff_fderiv.mp h).2.contDiffAt (nat_lt n).le]
  rfl

theorem Degree.direction (h : Degree (n+1) f) (v : Point) : Degree n (Jets.along v f) := by
  have d := (contDiff_infty_iff_fderiv.mp h.smooth).2
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp d,?_⟩
  intro x
  have z : iteratedFDeriv ℝ (n+1) (fderiv ℝ f) x = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_fderiv,h.high,norm_zero]
  ext u
  rw [along_eq h.smooth,z]
  rfl

theorem degree_of_along (h : ContDiff ℝ ∞ f) (d : ∀ v, Degree n (along v f)) :
    Degree (n+1) f := by
  refine ⟨h,?_⟩
  intro x
  ext u
  rw [iteratedFDeriv_succ_apply_right,← along_eq h,(d _).high]
  rfl

theorem along_coordinate (h : ContDiff ℝ ∞ f) (v : Point) (i : Fin 3) :
    along v (fun x => f x * x i) = (v i) • f + (fun x => along v f x * x i) := by
  ext x
  have e := ((h.differentiable (by simp) x).hasFDerivAt.mul
    (hasFDerivAt_apply (𝕜 := ℝ) i x)).fderiv
  change fderiv ℝ (f * (fun x => x i)) x v = v i*f x + fderiv ℝ f x v*x i
  rw [e,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem Degree.coordinate (h : Degree n f) (i : Fin 3) :
    Degree (n+1) (fun x => f x * x i) := by
  induction n generalizing f with
  | zero =>
    refine degree_of_along (h.smooth.mul (show ContDiff ℝ ∞ (fun x : Point => x i) by fun_prop)) ?_
    intro v
    rw [along_coordinate h.smooth]
    refine (h.scale _).add ?_
    have zero : along v f = 0 := by
      ext x
      have z : fderiv ℝ f x = 0 := by
        apply norm_eq_zero.mp
        rw [← norm_iteratedFDeriv_one,h.high,norm_zero]
      rw [Jets.along,z]
      rfl
    simp only [zero,Pi.zero_apply,zero_mul]
    exact degree_const _ _
  | succ n ih =>
    refine degree_of_along (h.smooth.mul (show ContDiff ℝ ∞ (fun x : Point => x i) by fun_prop)) ?_
    intro v
    rw [along_coordinate h.smooth]
    exact (h.scale _).add (ih (h.direction v))

end Critical.Cantor.Jets
end
