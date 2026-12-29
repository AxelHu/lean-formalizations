import NearbyLyapunov

/-! A common invariant slab. The gap is visible on the third
coordinate and the first-coordinate order is free of the choice
of eigenbasis near the original ordered basis. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

def slab : Set Point := Q ∩ Ici 0 ∩ {x | x 2 ≤ 19/10}

theorem slab_zero : (0:Point) ∈ slab := ⟨⟨zero_Q,mem_Ici.mpr le_rfl⟩,by norm_num [mem_setOf]⟩

theorem slab_compact : IsCompact slab :=
  (compact_Q.inter_right isClosed_Ici).inter_right
    (isClosed_le (continuous_apply 2) continuous_const)

theorem act_continuous (z : Params) (w : Path) : Continuous (act z w) := by
  rw [show act z w = (fun x => lin z w x + act z w 0) from funext (aff z w)]
  exact (lin z w).continuous.add continuous_const

theorem Small.lin_norm (h : Small z) (w : Path) : ‖lin z w‖ ≤ (61/100 : ℝ)^w.length := by
  induction w with
  | nil =>
    simpa only [lin,Projection.product,List.length_nil,pow_zero] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Point))
  | cons i w ih =>
    rw [List.length_cons,pow_succ']
    exact ((system z i).opNorm_comp_le (lin z w)).trans
      (mul_le_mul (h.contraction i) ih (norm_nonneg _) (by norm_num))

theorem Small.lin_unit (h : Small z) (w : Path) : ‖lin z w‖ ≤ 1 :=
  (h.lin_norm _).trans (pow_le_one₀ (by norm_num) (by norm_num))

theorem Small.dist_word (h : Small z) (w : Path) (x y : Point) :
    dist (act z w x) (act z w y) ≤ (61/100 : ℝ)^w.length * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,diff]
  exact (lin z w).le_of_opNorm_le (h.lin_norm w) _

theorem Small.shift_norm (h : Small z) (i : Bool) : ‖shift z i‖ ≤ 1001/1000 := by
  cases i
  · norm_num [shift]
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1001/1000)]
  intro j
  rw [Real.norm_eq_abs,shift,abs_le]
  constructor <;> linarith only [h.bias j]

theorem Small.in_Q (h : Small z) (w : Path) : MapsTo (act z w) Q Q := by
  intro x hx
  induction w with
  | nil => exact hx
  | cons i w ih =>
    rw [Q,mem_closedBall,dist_zero_right,act_cons]
    rw [Q,mem_closedBall,dist_zero_right] at ih
    exact (norm_add_le _ _).trans (le_trans (add_le_add
      (((system z i).le_of_opNorm_le (h.contraction i) _).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))) (h.shift_norm i)) (by norm_num))

theorem Small.height (h : Small z) (i : Bool) {x : Point} (a : x ∈ slab) :
    system z i x 2 ≤ 88/100 := by
  have b := (abs_le.mp (h.error i x 2)).2
  have d : ‖x‖ ≤ 3 := by simpa only [dist_zero_right] using mem_closedBall.mp a.1.1
  have e : z.1 2 * x 2 ≤ 455/1000 * (19/10) :=
    mul_le_mul h.last.2.le a.2 (a.1.2 _) (by norm_num)
  linarith only [b,d,e]

theorem Small.in_slab (h : Small z) (w : Path) : MapsTo (act z w) slab slab := by
  intro x hx
  induction w with
  | nil => exact hx
  | cons i w ih =>
    refine ⟨⟨h.in_Q _ hx.1.1,?_⟩,?_⟩
    · rw [act_cons]
      apply add_nonneg (h.positive i ih.1.2)
      cases i
      · exact le_rfl
      intro j
      exact le_trans (by norm_num) (h.bias j).1.le
    have b : shift z i 2 ≤ 1001/1000 := (le_abs_self _).trans
      ((norm_le_pi_norm (shift z i) 2).trans (h.shift_norm i))
    rw [mem_setOf_eq,act_cons,Pi.add_apply]
    linarith only [h.height i ih,b]

theorem Small.letter_gap (h : Small z) {x y : Point} (hx : x ∈ slab) (hy : y ∈ slab) :
    1/10 ≤ dist (act z [false] x) (act z [true] y) := by
  have b := (coord (act z [true] y) (act z [false] x) 2).2
  rw [dist_comm] at b
  simp only [act_cons,act_nil,Pi.add_apply] at b ⊢
  have c : 0 ≤ system z true y 2 := h.positive true hy.1.2 2
  have e : 999/1000 < shift z true 2 := (h.bias 2).1
  have f : shift z false 2 = 0 := rfl
  linarith only [h.height false hx,b,c,e,f]

theorem Small.gap (h : Small z) {i j : Bool} (ne : i ≠ j)
    {x y : Point} (hx : x ∈ slab) (hy : y ∈ slab) :
    1/10 ≤ dist (act z [i] x) (act z [j] y) := by
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact h.letter_gap hx hy
  · rw [dist_comm]
    exact h.letter_gap hy hx
  exact (ne rfl).elim

theorem Small.inverse_dist (h : Small z) (i : Bool) (x y : Point) :
    dist x y ≤ 3 * dist (act z [i] x) (act z [i] y) := by
  rw [dist_eq_norm,dist_eq_norm,diff]
  exact h.lower i _

theorem Small.separate (h : Small z) {u v : Path} (len : u.length = v.length)
    (ne : u ≠ v) {x y : Point} (hx : x ∈ slab) (hy : y ∈ slab) :
    (1/10:ℝ)^u.length ≤ dist (act z u x) (act z v y) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons i u ih =>
    cases v with
    | nil => simp at len
    | cons j v =>
      rw [List.length_cons,pow_succ']
      by_cases e : i = j
      · subst j
        have b := (ih (by simpa using len : u.length = v.length)
          (fun eq => ne (by rw [eq]))).trans (h.inverse_dist i (act z u x) (act z v y))
        change 1/10 * _ ≤ dist (act z [i] (act z u x)) (act z [i] (act z v y))
        linarith only [b,dist_nonneg (x := act z [i] (act z u x)) (y := act z [i] (act z v y))]
      exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/10)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans
          (h.gap e (h.in_slab u hx) (h.in_slab v hy))

theorem Small.exponential (h : Small z) : ExponentialSeparation (system z) (shift z) :=
  ⟨1/10,by norm_num,fun _ _ len ne => h.separate len ne slab_zero slab_zero⟩

end Critical.Cantor.Near
end
