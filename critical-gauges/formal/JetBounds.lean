import JetAffine

/-! Uniform estimates for derivatives of an affine pullback.
No Taylor series or arithmetic separation of monomials enters here. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

variable {g : Point → ℝ} {N n : ℕ}

abbrev Tensor (n : ℕ) := Point [×n]→L[ℝ] ℝ

theorem tensor_fd (n : ℕ) : FiniteDimensional ℝ (Tensor n) := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Point ℝ).toLinearEquiv.symm.finiteDimensional
  | succ n ih =>
    letI : FiniteDimensional ℝ (Tensor n) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Point) ℝ).toLinearEquiv.symm.finiteDimensional

theorem nat_lt (n : ℕ) : (n : WithTop ℕ∞) < ∞ :=
  WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)

theorem jet_word (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    iteratedFDeriv ℝ n (g ∘ word w) x =
      (iteratedFDeriv ℝ n g (word w x)).compContinuousLinearMap (fun _ => partLin w) := by
  have e : g ∘ word w = (fun u => g (u+word w 0)) ∘ partLin w := by
    ext y
    simp only [Function.comp_apply,partLin_apply,sub_add_cancel]
  have c : ContDiff ℝ ∞ (fun u => g (u+word w 0)) := by fun_prop
  rw [e,(partLin w).iteratedFDeriv_comp_right c x (nat_lt n).le,
    iteratedFDeriv_comp_add_right,partLin_apply,sub_add_cancel]

theorem upper_word (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (g ∘ word w) x‖ ≤
      ‖iteratedFDeriv ℝ n g (word w x)‖ * ((61/100:ℝ)^w.length)^n := by
  rw [jet_word h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (word_norm w) n)
    (norm_nonneg _)

theorem undo_jet (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    iteratedFDeriv ℝ n g (word w x) =
      (iteratedFDeriv ℝ n (g ∘ word w) x).compContinuousLinearMap (fun _ => undo w) := by
  rw [jet_word h]
  ext a
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,right_inverse]

theorem lower_word (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n g (word w x)‖ ≤
      ‖iteratedFDeriv ℝ n (g ∘ word w) x‖ * (inverseCost^w.length)^n := by
  rw [undo_jet h w n x]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (undo_bound w) n)
    (norm_nonneg _)

theorem jet_scale (h : ContDiff ℝ ∞ g) (c : ℝ) (pc : 0 ≤ c) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (c • g) x‖ = c * ‖iteratedFDeriv ℝ n g x‖ := by
  rw [iteratedFDeriv_const_smul_apply (h.of_le (nat_lt n).le).contDiffAt,
    norm_smul,Real.norm_of_nonneg pc]

theorem jet_lip (h : ContDiff ℝ ∞ g) {C : ℝ}
    (bd : ∀ x ∈ Q, ‖iteratedFDeriv ℝ (n+1) g x‖ ≤ C)
    {x y : Point} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y‖ ≤ C * ‖x-y‖ := by
  apply convex_Q.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h.differentiable_iteratedFDeriv (m := n) (nat_lt n)) z) _ hy hx
  intro z hz
  rw [norm_fderiv_iteratedFDeriv]
  exact bd z hz

theorem jet2_lip (h : ContDiff ℝ ∞ g) {C : ℝ}
    (bd : ∀ x ∈ Q, ‖iteratedFDeriv ℝ (n+2) g x‖ ≤ C)
    {x y : Point} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖fderiv ℝ (iteratedFDeriv ℝ n g) x - fderiv ℝ (iteratedFDeriv ℝ n g) y‖ ≤ C * ‖x-y‖ := by
  have b := jet_lip h (n := n+1) bd hx hy
  rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,
    ← dist_eq_norm,(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Point) ℝ).symm.isometry.dist_eq,dist_eq_norm] at b
  exact b

theorem scalar2_lip (h : ContDiff ℝ ∞ g) {C : ℝ}
    (bd : ∀ x ∈ Q, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C)
    {x y : Point} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * ‖x-y‖ := by
  apply convex_Q.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).differentiable
      (by simp) z) _ hy hx
  intro z hz
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact bd z hz

end Critical.Cantor.Jets
end
