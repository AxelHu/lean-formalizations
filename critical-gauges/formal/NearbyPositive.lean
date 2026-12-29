import NearbyOrdered
import ProjectionBridge

/-! Strict order, contraction and a common lower singular value bound. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

theorem row (A : End) (x : Point) (j : Fin 3) :
    A x j = x 0 * A ex j + x 1 * A ey j + x 2 * A ez j := by
  conv_lhs => rw [expand x]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem Small.bounds (h : Small z) (j : Fin 3) :
    44/100 ≤ z.1 j ∧ z.1 j ≤ 605/1000 := by
  fin_cases j <;> constructor <;> linarith! only [h.first,h.middle,h.last]

theorem remainder (z : Params) (x : Point) (j : Fin 3) :
    system z true x j - system z false x j =
      x 0 * (z.2.1 ex j - diagonal z.1 ex j) +
      x 1 * (z.2.1 ey j - diagonal z.1 ey j) +
      x 2 * (z.2.1 ez j - diagonal z.1 ez j) := by
  rw [row _ x j,row (system z false) _ _]
  simp only [system]
  ring

theorem Small.ordered (h : Small z) {x : Point} (hx : 0 ≤ x) :
    system z false x ≤ system z true x := by
  intro j
  apply sub_nonneg.mp
  rw [remainder z]
  exact add_nonneg (add_nonneg
    (mul_nonneg (hx 0) (sub_nonneg.mpr (h.colx j).1.le))
    (mul_nonneg (hx 1) (sub_nonneg.mpr (h.coly j).1.le)))
    (mul_nonneg (hx 2) (sub_nonneg.mpr (h.colz j).1.le))

theorem Small.below (h : Small z) (i : Bool) {x : Point} (hx : 0 ≤ x) (j : Fin 3) :
    z.1 j * x j ≤ system z i x j := by
  cases i
  · exact le_rfl
  exact h.ordered hx j

theorem Small.positive (h : Small z) (i : Bool) {x : Point} (hx : 0 ≤ x) :
    0 ≤ system z i x := fun j =>
  (mul_nonneg (le_trans (by norm_num) (h.bounds j).1) (hx j)).trans (h.below i hx j)

theorem Small.monotone (h : Small z) (i : Bool) : Monotone (system z i) := by
  intro x y hxy
  have a := h.positive i (sub_nonneg.mpr hxy)
  rwa [map_sub, sub_nonneg] at a

theorem Small.error (h : Small z) (i : Bool) (x : Point) (j : Fin 3) :
    |system z i x j - z.1 j * x j| ≤ (3/1000) * ‖x‖ := by
  cases i
  · rw [system,diagonal_apply,sub_self,abs_zero]
    positivity
  have b (k : Fin 3) {v : Point} (e : EntryClose z v) :
      |x k * (z.2.1 v j - diagonal z.1 v j)| ≤ ‖x‖ * (1/1000) := by
    rw [abs_mul]
    refine mul_le_mul (norm_le_pi_norm x k) ?_ (abs_nonneg _) (norm_nonneg x)
    rw [abs_of_pos (sub_pos.mpr (e j).1)]
    linarith only [e j]
  change |system z true x j - system z false x j| ≤ _
  rw [remainder z]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (b 0 h.colx) (b 1 h.coly)))
    (b 2 h.colz)).trans_eq (by ring))

theorem Small.row_bound (h : Small z) (i : Bool) (x : Point) (j : Fin 3) :
    |system z i x j| ≤ (z.1 j + 3/1000) * ‖x‖ := by
  have p : 0 ≤ z.1 j := le_trans (by norm_num) (h.bounds j).1
  have a : |z.1 j * x j| ≤ z.1 j * ‖x‖ := by
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) p
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp a,abs_le.mp (h.error i x j)]

theorem Small.rows (h : Small z) (i : Bool) (x : Point) :
    |system z i x 0| ≤ (61/100)*‖x‖ ∧
      |system z i x 1| ≤ (51/100)*‖x‖ ∧
      |system z i x 2| ≤ (46/100)*‖x‖ := by
  refine ⟨(h.row_bound i x _).trans ?_,(h.row_bound i x _).trans ?_,(h.row_bound i x _).trans ?_⟩
  all_goals apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  all_goals linarith only [h.first,h.middle,h.last]

theorem Small.contraction (h : Small z) (i : Bool) : ‖system z i‖ ≤ 61/100 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  exact (h.row_bound i x j).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.bounds j]) (norm_nonneg _))

theorem Small.lower (h : Small z) (i : Bool) (x : Point) :
    ‖x‖ ≤ 3 * ‖system z i x‖ := by
  have top : ∀ j, |x j| ≤ (‖system z i x‖ + 3/1000*‖x‖) / (44/100) := by
    intro j
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<44/100)]
    have p : 0 ≤ z.1 j := le_trans (by norm_num) (h.bounds j).1
    have a : |z.1 j * x j| ≤ ‖system z i x‖ + 3/1000*‖x‖ := by
      have b : |system z i x j| ≤ ‖system z i x‖ := norm_le_pi_norm (system z i x) j
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp (h.error i x j),abs_le.mp b]
    rw [abs_mul,abs_of_nonneg p,mul_comm] at a
    exact (mul_le_mul_of_nonneg_left (h.bounds j).1 (abs_nonneg _)).trans a
  linarith only [coord3 x _ (by positivity) (top 0) (top 1) (top 2),norm_nonneg (system z i x)]

theorem Small.bijective (h : Small z) (i : Bool) : Function.Bijective (system z i) := by
  have a : Function.Injective (system z i) := by
    intro x y e
    have b := h.lower i (x-y)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
  exact ⟨a,LinearMap.surjective_of_injective (f := (system z i).toLinearMap) a⟩

theorem Small.euclidean (h : Small z) : EuclideanContractions (system z) := by
  refine ⟨19/20,by norm_num,by norm_num,?_⟩
  intro i x
  obtain ⟨a,b,c⟩ := h.rows i x
  have sq {x z : ℝ} (h : |x| ≤ z) : x^2 ≤ z^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  simp only [square,Pi.zero_apply,sub_zero] at *
  have g := sup_le_euclid x
  simp only [square,Pi.zero_apply,sub_zero] at g
  linarith only [sq a,sq b,sq c,g,sq_nonneg ‖x‖]

end Critical.Cantor.Near
end
