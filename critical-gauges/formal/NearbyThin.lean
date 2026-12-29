import NearbyPositive

/-! Bounds for all positive products, uniform in the open chart.
The first row and the first column stay in the same closed cone. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

abbrev lin (z : Params) (w : Path) := product (system z) w
abbrev act (z : Params) (w : Path) := affineWord (system z) (shift z) w
def spanX (z : Params) (w : Path) := lin z w ex 0
def Thin (x : Point) := 0 ≤ x ∧ x 1 ≤ x 0 ∧ x 2 ≤ x 0

@[simp] theorem lin_nil (z : Params) (x : Point) : lin z [] x = x := rfl
@[simp] theorem act_nil (z : Params) (x : Point) : act z [] x = x := rfl
@[simp] theorem spanX_nil (z : Params) : spanX z [] = 1 := rfl

theorem lin_cons (z : Params) (i : Bool) (w : Path) (x : Point) :
    lin z (i::w) x = system z i (lin z w x) := rfl

theorem act_cons (z : Params) (i : Bool) (w : Path) (x : Point) :
    act z (i::w) x = system z i (act z w x) + shift z i := rfl

theorem lin_app (z : Params) (u v : Path) (x : Point) :
    lin z (u++v) x = lin z u (lin z v x) := by
  induction u <;> simp [lin_cons, *]

theorem act_app (z : Params) (u v : Path) (x : Point) :
    act z (u++v) x = act z u (act z v x) := by
  induction u <;> simp [act_cons, *]

theorem diff (z : Params) (w : Path) (x y : Point) :
    act z w x - act z w y = lin z w (x-y) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [act_cons,act_cons,lin_cons,add_sub_add_right_eq_sub,← map_sub,ih]

theorem aff (z : Params) (w : Path) (x : Point) :
    act z w x = lin z w x + act z w 0 := by
  rw [← sub_eq_iff_eq_add]
  simpa using diff z w x 0

theorem thin_ex : Thin ex := by
  refine ⟨?_,by norm_num [ex]⟩
  intro i
  fin_cases i <;> norm_num [ex]

theorem thin_one : Thin 1 := ⟨zero_le_one,le_rfl,le_rfl⟩

theorem Thin.norm {x : Point} (a : Thin x) : ‖x‖ = x 0 := by
  have b (j : Fin 3) : |x j| = x j := abs_of_nonneg (a.1 j)
  refine le_antisymm (coord3 x _ (a.1 0) (b 0).le ((b 1).le.trans a.2.1)
    ((b 2).le.trans a.2.2)) ?_
  exact (le_abs_self _).trans (norm_le_pi_norm x 0)

theorem Small.first_row (h : Small z) (i : Bool) {x : Point} (a : Thin x) :
    (59/100) * x 0 ≤ system z i x 0 ∧ system z i x 0 ≤ (61/100) * x 0 := by
  refine ⟨le_trans (mul_le_mul_of_nonneg_right h.first.1.le (a.1 _)) (h.below i a.1 _),
    (le_abs_self _).trans ?_⟩
  simpa only [a.norm] using (h.rows i x).1

theorem Small.thin (h : Small z) (i : Bool) {x : Point} (a : Thin x) : Thin (system z i x) := by
  have e := (h.first_row i a).1
  have b := (h.rows i x).2
  rw [a.norm] at b
  have p : 0 ≤ x 0 := a.1 _
  refine ⟨h.positive i a.1,(le_abs_self _).trans (b.1.trans ?_),
    (le_abs_self _).trans (b.2.trans ?_)⟩ <;> linarith only [p,e]

theorem Small.thin_product (h : Small z) (u : Path) {x : Point} (a : Thin x) :
    Thin (lin z u x) := by
  induction u with
  | nil => exact a
  | cons i u ih => exact h.thin i ih

theorem Small.monotone_product (h : Small z) (u : Path) : Monotone (lin z u) := by
  induction u with
  | nil => exact monotone_id
  | cons i u ih => exact (h.monotone i).comp ih

theorem Small.product_positive (h : Small z) (u : Path) {x : Point} (a : 0 ≤ x) :
    0 ≤ lin z u x := by simpa only [map_zero] using h.monotone_product u a

theorem Small.powers (h : Small z) (u : Path) :
    (59/100 : ℝ)^u.length ≤ spanX z u ∧ spanX z u ≤ (61/100 : ℝ)^u.length := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.length_cons,pow_succ',pow_succ']
    have a := h.first_row i (h.thin_product u thin_ex)
    exact ⟨le_trans (mul_le_mul_of_nonneg_left ih.1 (by norm_num)) a.1,
      le_trans a.2 (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

theorem Small.span_pos (h : Small z) (u : Path) : 0 < spanX z u :=
  lt_of_lt_of_le (by positivity) (h.powers u).1

end Critical.Cantor.Near
end
