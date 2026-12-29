import JetTests

/-! If all directional tests vanish, all positive-order derivatives
vanish at every finite-orbit point. In particular any function with a
nonconstant jet at zero has a successful test. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem first_order {g : Point → F} (diff : Differentiable ℝ g)
    {L : ℝ} (pl : 0 ≤ L)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x-y‖)
    {x y z : Point} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    {r : ℝ} (ax : ‖x-z‖ ≤ r) (ay : ‖y-z‖ ≤ r) :
    ‖g y-g x-fderiv ℝ g z (y-x)‖ ≤ L*r*‖y-x‖ := by
  have c := convex_Q.inter (convex_closedBall z r)
  apply c.norm_image_sub_le_of_norm_fderiv_le' (fun t _ => diff t) _
    ⟨hx,mem_closedBall.mpr ((dist_eq_norm _ _).le.trans ax)⟩
    ⟨hy,mem_closedBall.mpr ((dist_eq_norm _ _).le.trans ay)⟩
  intro t ht
  exact (lip t ht.1 _ hz).trans (mul_le_mul_of_nonneg_left
    ((dist_eq_norm _ _).ge.trans (mem_closedBall.mp ht.2)) pl)

theorem all_vanish {g : Point → F} (diff : Differentiable ℝ g)
    {L : ℝ} (pl : 0 ≤ L)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x-y‖)
    (zero : ∀ w, g (word w 0) = 0) (w : Path) : fderiv ℝ g (word w 0) = 0 := by
  apply decay_test head_ne w _ (L*‖headPoint‖*‖headPoint‖)
  intro n
  have b : ‖word (trial w n) 0 - word w 0‖ ≤ (3/5:ℝ)^n * ‖headPoint‖ := by
    rw [trial_point]
    exact shifted w headPoint n
  have a : ‖word w 0 - word w 0‖ ≤ (3/5:ℝ)^n * ‖headPoint‖ := by
    rw [sub_self,norm_zero]
    positivity
  have h := first_order diff pl lip (word_Q w zero_Q) (word_Q (trial w n) zero_Q)
    (word_Q w zero_Q) a b
  have t := h.trans (mul_le_mul_of_nonneg_left b (by positivity))
  rw [zero,zero,sub_zero,zero_sub,norm_neg,trial_point,← partLin_apply] at t
  exact t.trans_eq (by rw [← pow_mul,mul_comm 2,pow_mul]; ring)

variable {g : Point → ℝ}

theorem tensor_cap (smooth : ContDiff ℝ ∞ g) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Q, ‖iteratedFDeriv ℝ n g x‖ ≤ L := by
  obtain ⟨x,_,h⟩ := compact_Q.exists_isMaxOn ⟨_,zero_Q⟩
    (smooth.continuous_iteratedFDeriv (nat_lt n).le).norm.continuousOn
  exact ⟨_,norm_nonneg _,fun _ hy => h hy⟩

theorem flat_orbit (smooth : ContDiff ℝ ∞ g)
    (miss : ∀ w, fderiv ℝ g (word w 0) (partLin w ex) = 0) :
    ∀ n : ℕ, 0 < n → ∀ w, iteratedFDeriv ℝ n g (word w 0) = 0 := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨L,p,b⟩ := tensor_cap smooth 2
    intro w
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_one,
      first_vanish p _ (fun _ hx _ hy => scalar2_lip smooth b hx hy) miss w,norm_zero]
  | succ n _ ih =>
    obtain ⟨L,p,b⟩ := tensor_cap smooth (n+2)
    intro w
    have d := smooth.differentiable_iteratedFDeriv (nat_lt n)
    have e := all_vanish d p (fun _ hx _ hy => jet2_lip smooth b hx hy) ih w
    apply norm_eq_zero.mp
    rw [← norm_fderiv_iteratedFDeriv]
    exact norm_eq_zero.mpr e

def NonflatAt (g : Point → ℝ) (x : Point) :=
  ∃ n : ℕ, 0 < n ∧ iteratedFDeriv ℝ n g x ≠ 0

theorem successful_test (smooth : ContDiff ℝ ∞ g) (nonflat : NonflatAt g 0) :
    ∃ w, fderiv ℝ (g ∘ word w) 0 ex ≠ 0 := by
  by_contra! miss
  obtain ⟨n,p,nz⟩ := nonflat
  apply nz
  apply flat_orbit smooth _ n p []
  intro w
  have d := (smooth.differentiable (by simp) (word w 0)).hasFDerivAt
  have h := miss w
  rw [(d.comp 0 (derivative_word w 0)).fderiv,ContinuousLinearMap.comp_apply] at h
  exact h

end Critical.Cantor.Jets
end
