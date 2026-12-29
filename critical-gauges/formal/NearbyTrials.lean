import NearbyLaw
import JetMain

/-! Input to the moving-parameter compact test. The universal rate
(0.61)^2 is still below every diagonal entry of the first map. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

def down (z : Params) (n : ℕ) (x : Point) := lin z (List.replicate n false) x

theorem drop_coordinate (z : Params) (n : ℕ) (x : Point) (i : Fin 3) :
    down z n x i = (z.1 i)^n * x i := by
  induction n with
  | zero => simp [down]
  | succ n ih =>
    rw [down,List.replicate_succ,lin_cons,system,diagonal_apply,← down,ih,pow_succ',mul_assoc]

theorem down_eq (z : Params) (n : ℕ) (x : Point) :
    down z n x = diag (z.1 0) (z.1 1) (z.1 2) n x := by
  ext i
  fin_cases i <;> simp [drop_coordinate,diag]

theorem zeros (z : Params) (n : ℕ) :
    act z (List.replicate n false) = down z n := by
  funext x
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,act_cons,ih,shift,add_zero]
    simp only [down,List.replicate_succ,lin_cons]

theorem Small.onto (h : Small z) (w : Path) : Function.Surjective (lin z w) := by
  induction w with
  | nil => exact Function.surjective_id
  | cons i w ih => exact (h.bijective i).2.comp ih

theorem Small.injective (h : Small z) (w : Path) : Function.Injective (lin z w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons i w ih => exact (h.bijective i).1.comp ih

theorem Small.down_bound (h : Small z) (n : ℕ) (x : Point) :
    ‖down z n x‖ ≤ (61/100:ℝ)^n * ‖x‖ := by
  simpa only [List.length_replicate] using
    (lin z (List.replicate n false)).le_of_opNorm_le (h.lin_norm _) x

theorem Small.short (h : Small z) (w : Path) (x : Point) (n : ℕ) :
    ‖lin z w (down z n x)‖ ≤ (61/100:ℝ)^n * ‖x‖ :=
  ((lin z w).le_of_opNorm_le (h.lin_unit w) _).trans
    ((one_mul _).le.trans (h.down_bound n x))

theorem Small.bright_bias (h : Small z) : Bright z.2.2 :=
  fun i => ne_of_gt (lt_trans (by norm_num) (h.bias i).1)

theorem Small.bright_column (h : Small z) : Bright (z.2.1 ex) := by
  intro i
  have b : 0 ≤ diagonal z.1 ex i := h.positive false thin_ex.1 i
  exact (b.trans_lt (h.colx i).1).ne'

theorem trial_point (z : Params) (w : Path) (n : ℕ) :
    act z (trial w n) 0 - act z w 0 = lin z w (down z n z.2.2) := by
  rw [trial,act_app,act_app,zeros,diff]
  simp only [act_cons,act_nil,map_zero,zero_add,sub_zero,shift]

theorem trial_linear (z : Params) (w : Path) (n : ℕ) :
    lin z (trial w n) ex = lin z w (down z n (z.2.1 ex)) := by
  rw [trial,lin_app,lin_app]
  rfl

theorem Small.bias_short (h : Small z) (w : Path) (n : ℕ) :
    ‖act z (trial w n) 0 - act z w 0‖ ≤ (61/100:ℝ)^n * 3 := by
  have b : ‖z.2.2‖ ≤ 1001/1000 := h.shift_norm true
  rw [trial_point]
  exact (h.short _ _ _).trans (mul_le_mul_of_nonneg_left (b.trans (by norm_num)) (by positivity))

theorem Small.column_short (h : Small z) (w : Path) (n : ℕ) :
    ‖lin z (trial w n) ex‖ ≤ (61/100:ℝ)^n * 3 := by
  have b : ‖z.2.1 ex‖ ≤ (61/100)*‖ex‖ :=
    (system z true).le_of_opNorm_le (h.contraction true) _
  rw [show ‖ex‖ = 1 from thin_ex.norm] at b
  rw [trial_linear]
  exact (h.short _ _ _).trans (mul_le_mul_of_nonneg_left (b.trans (by norm_num)) (by positivity))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Small.vanish (h : Small z) {v : Point} (hv : Bright v) (w : Path)
    (D : Point →L[ℝ] F) (C : ℝ) (b : ∀ n : ℕ,
      ‖D (lin z w (down z n v))‖ ≤ C * ((61/100:ℝ)^2)^n) : D = 0 := by
  have e : D.comp (lin z w) = 0 := by
    apply linear_test hv (a := z.1 0) (b := z.1 1) (c := z.1 2)
      (d := (61/100)^2) (C := C)
    · linarith only [h.first,h.middle]
    · linarith only [h.middle,h.last]
    · linarith only [h.last]
    · norm_num
    intro n
    rw [← down_eq]
    exact b n
  ext x
  obtain ⟨u,rfl⟩ := h.onto w x
  exact DFunLike.congr_fun e u

end Critical.Cantor.Near
end
