import CriticalRoot

/-! Uniqueness from monotonicity in each of the digits. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Filter Topology Quad

theorem change_bit (u v : Path) : size (u++false::v) ≤ size (u++true::v) := by
  obtain ⟨b,c,pa,pb,pc,_,_,h⟩ := top_row u
  obtain ⟨x,y,z,_,_⟩ := column (show Cone first 0 by norm_num [Cone,first]) v
  have e : 0 ≤ drift (word v first) - drift (word v 0) := by
    unfold drift
    linarith
  unfold size
  simp only [append,Function.comp_apply,h,word,branch,left,right,
    Matrix.cons_val_zero,Matrix.cons_val_one,third]
  linarith only [mul_nonneg pa.le e,mul_nonneg pb e,mul_nonneg pc e]

variable {p q : ℝ}

theorem Range.monotone_tail (h : Range p) (u : Path) (n : ℕ) :
    avg p (fun w => log (size w)) n (u++[false]) ≤
      avg p (fun w => log (size w)) n (u++[true]) := by
  have e (v : Path) :
      log (size ((u++[false])++v)) ≤ log (size ((u++[true])++v)) := by
    simp only [List.append_assoc,List.singleton_append]
    exact log_le_log (size_pos _) (change_bit u v)
  have a := avg_mono h.1.le h.lt.le (f := fun v => log (size ((u++[false])++v)))
    (g := fun v => log (size ((u++[true])++v))) e n []
  rw [← avg_shift p (fun w => log (size w)) n (u++[false]),
    ← avg_shift p (fun w => log (size w)) n (u++[true]),List.append_nil,List.append_nil] at a
  exact a

theorem scale_mono (a : Range p) (b : Range q) (le : p ≤ q) (n : ℕ) :
    scaleSum p n ≤ scaleSum q n := by
  suffices ∀ u : Path, avg p (fun w => log (size w)) n u ≤
      avg q (fun w => log (size w)) n u from this []
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro u
    have x := mul_le_mul_of_nonneg_left (ih (u++[false])) a.left.le
    have y := mul_le_mul_of_nonneg_left (ih (u++[true])) a.1.le
    have z := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (b.monotone_tail u n))
    simp only [avg]
    linarith only [x,y,z]

theorem tangent {x y : ℝ} (px : 0 < x) (py : 0 < y) :
    x*(log y - log x) ≤ y-x := by
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos py px)) px.le
  rwa [log_div py.ne' px.ne',mul_sub x (y/x) 1,mul_div_cancel₀ _ px.ne',mul_one] at e

theorem entropy_strict (a : Range p) (b : Range q) (lt : p < q) : ent p < ent q := by
  have t := log_lt_log b.1 (show q < 1-q by linarith only [b.2])
  have e := mul_pos (sub_pos.mpr lt) (sub_pos.mpr t)
  unfold ent
  linarith only [tangent a.left b.left,tangent a.1 b.1,e]

theorem CriticalRate.not_less (a : CriticalRate p) (b : CriticalRate q) : ¬ p < q := by
  intro lt
  have le := le_of_tendsto_of_tendsto a.2 b.2 (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (scale_mono a.1 b.1 lt.le n) (Nat.cast_nonneg n))
  linarith only [le,entropy_strict a.1 b.1 lt]

theorem CriticalRate.unique (a : CriticalRate p) (b : CriticalRate q) : p = q :=
  le_antisymm (le_of_not_gt (b.not_less a)) (le_of_not_gt (a.not_less b))

theorem critical_iff : CriticalRate p ↔ Centered p := by
  refine ⟨fun a => ?_,fun c => c.rate⟩
  obtain ⟨q,_,c⟩ := centered_exists
  rwa [a.unique c.rate]

theorem unique_rate : ∃! p : ℝ, CriticalRate p := by
  obtain ⟨p,_,c⟩ := centered_exists
  exact ⟨p,c.rate,fun _ a => a.unique c.rate⟩

end Critical.Cantor.Walk
