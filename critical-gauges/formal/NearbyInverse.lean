import NearbyInterval

/-! Global inverse estimates for pullbacks on the invariant ball. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

theorem inverse_room : 3 ≤ inverseCost := by
  have b (i : Bool) : 1 ≤ ‖undo [i]‖ := by
    have a := (partLin [i]).le_of_opNorm_le (word_unit [i]) (undo [i] ex)
    rw [right_inverse,one_mul] at a
    have q := a.trans ((undo [i]).le_opNorm ex)
    rwa [show ‖ex‖ = 1 from thin_ex.norm,mul_one] at q
  unfold inverseCost
  linarith only [b false,b true]

def inverse (s : Small z) (w : Path) : End :=
  (ContinuousLinearEquiv.ofBijective (lin z w)
    (LinearMap.ker_eq_bot.mpr (s.injective w))
    (LinearMap.range_eq_top.mpr (s.onto w))).symm.toContinuousLinearMap

theorem undo_lin (s : Small z) (w : Path) (x : Point) :
    lin z w (inverse s w x) = x :=
  (ContinuousLinearEquiv.ofBijective (lin z w)
    (LinearMap.ker_eq_bot.mpr (s.injective w))
    (LinearMap.range_eq_top.mpr (s.onto w))).apply_symm_apply x

theorem inverse_bound (s : Small z) (w : Path) : ‖inverse s w‖ ≤ inverseCost^w.length := by
  have c : 0 < inverseCost := zero_lt_one.trans_le cost_large
  have b (v : Path) (y : Point) : ‖y‖ ≤ inverseCost^v.length * ‖lin z v y‖ := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,pow_succ,mul_assoc,lin_cons]
      exact ih.trans (mul_le_mul_of_nonneg_left ((s.lower i _).trans
        (mul_le_mul_of_nonneg_right inverse_room (norm_nonneg _))) (by positivity))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  simpa only [undo_lin] using b w (inverse s w x)

theorem inverse_point (s : Small z) (i : Bool) {x : Point} (hx : x ∈ Q) :
    ∃ u ∈ hull, act z [i] u = x := by
  let y := act z [i] 0
  have hy : y ∈ Q := s.in_Q [i] zero_Q
  have a : ‖x-y‖ ≤ 6 := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle x 0 y,dist_comm (0:Point) y,
      mem_closedBall.mp hx,mem_closedBall.mp hy]
  refine ⟨inverse s [i] (x-y),?_,?_⟩
  · rw [hull,mem_closedBall,dist_zero_right,radius,mul_comm]
    have b : ‖inverse s [i]‖ ≤ inverseCost := by simpa using inverse_bound s [i]
    exact ((inverse s [i]).le_of_opNorm_le b _).trans
      (mul_le_mul_of_nonneg_left a (zero_le_one.trans cost_large))
  rw [aff,undo_lin]
  exact sub_add_cancel _ _

theorem smooth_act (z : Params) (w : Path) : ContDiff ℝ ∞ (act z w) := by
  rw [show act z w = (fun x => lin z w x + act z w 0) from funext (aff z w)]
  fun_prop

theorem derivative_act (z : Params) (w : Path) (x : Point) :
    HasFDerivAt (act z w) (lin z w) x := by
  rw [show act z w = (fun t => lin z w t + act z w 0) from funext (aff z w)]
  exact (lin z w).hasFDerivAt.add_const _

variable {g : Point → ℝ}

theorem affine_jet (A : End) (b : Point) (h : ContDiff ℝ ∞ g) (n : ℕ) (x : Point) :
    iteratedFDeriv ℝ n (g ∘ (fun u => A u + b)) x =
      (iteratedFDeriv ℝ n g (A x + b)).compContinuousLinearMap (fun _ => A) := by
  have c : ContDiff ℝ ∞ (fun u => g (u+b)) := by fun_prop
  rw [show g ∘ (fun u => A u + b) = (fun u => g (u+b)) ∘ A from rfl,
    A.iteratedFDeriv_comp_right c x (nat_lt n).le,iteratedFDeriv_comp_add_right]

theorem jet_word (z : Params) (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    iteratedFDeriv ℝ n (g ∘ act z w) x =
      (iteratedFDeriv ℝ n g (act z w x)).compContinuousLinearMap (fun _ => lin z w) := by
  have r := affine_jet (lin z w) (act z w 0) h n x
  rw [← aff z w x,← show act z w = (fun u => lin z w u + act z w 0) from funext (aff z w)] at r
  exact r

theorem upper_word (s : Small z) (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (g ∘ act z w) x‖ ≤
      ‖iteratedFDeriv ℝ n g (act z w x)‖ * ((61/100:ℝ)^w.length)^n := by
  rw [jet_word z h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (s.lin_norm w) n)
    (norm_nonneg _)

theorem undo_jet (s : Small z) (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    iteratedFDeriv ℝ n g (act z w x) =
      (iteratedFDeriv ℝ n (g ∘ act z w) x).compContinuousLinearMap (fun _ => inverse s w) := by
  rw [jet_word z h]
  ext a
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,undo_lin]

theorem lower_word (s : Small z) (h : ContDiff ℝ ∞ g) (w : Path) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n g (act z w x)‖ ≤
      ‖iteratedFDeriv ℝ n (g ∘ act z w) x‖ * (inverseCost^w.length)^n := by
  rw [undo_jet s h w n x]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (inverse_bound s w) n)
    (norm_nonneg _)

end Critical.Cantor.Near
end
