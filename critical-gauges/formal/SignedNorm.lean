import SignedWords

/-! The same second logarithmic moment controls the normalized matrix and
the extra central coordinate. -/
noncomputable section
open MeasureTheory Filter Topology Module
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Selected.Spectral Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ}
def stepCost (x : UnitsOf d) :=
  max 0 (height x.val) + |removeLog x.val|

def totalCost (x : UnitsOf d) := ((d:ℝ)+1) * stepCost x

theorem step_nonneg (x : UnitsOf d) : 0 ≤ stepCost x :=
  add_nonneg (le_max_left _ _) (abs_nonneg _)

theorem cost_nonneg (x : UnitsOf d) : 0 ≤ totalCost x :=
  mul_nonneg (by positivity) (step_nonneg _)

theorem step_total (w : List (UnitsOf d)) :
    toll totalCost w = ((d:ℝ)+1) * toll stepCost w := by
  induction w with
  | nil => simp [toll]
  | cons a w ih =>
    change totalCost a + toll totalCost w = ((d:ℝ)+1) * (stepCost a + toll stepCost w)
    rw [ih,mul_add,totalCost]

theorem bound_top (hd : 0 < d) (w : List (UnitsOf d)) :
    height (raw w) + |removeLog (raw w)| ≤ toll stepCost w := by
  haveI : Nontrivial (Space d) := (finrank_pos_iff (R := ℝ)).mp ((rankD d).symm ▸ hd)
  induction w with
  | nil =>
    rw [show raw ([] : List (UnitsOf d)) = 1 by rfl]
    simp [height,removeLog,det_identity,toll]
  | cons a w ih =>
    have mul : raw (a::w) = a.val * raw w := List.prod_cons
    have eq : removeLog (a.val * raw w) = removeLog a.val + removeLog (raw w) := by
      rw [removeLog,det_mul_op,abs_mul,Real.log_mul (determinant_positive a.property).ne'
        (determinant_positive (raw_inj w)).ne',add_div]
      rfl
    rw [mul,eq]
    have top := comp_log a.property (raw_inj w)
    have price := le_max_right 0 (height a.val)
    have bot := abs_add_le (removeLog a.val) (removeLog (raw w))
    change _ ≤ max 0 (height a.val) + |removeLog a.val| + toll stepCost w
    linarith only [ih,top,price,bot]

theorem cartan_word (hd : 0 < d) (w : List (UnitsOf d)) (ok : state polarity w = 1) :
    cartan (liftWord hd w) = logs d (neutral (raw w)) := by
  funext i
  rw [cartan,lift_positive _ _ ok,coordinates,LinearEquiv.apply_symm_apply]
  rfl

theorem bound_word (hd : 0 < d) (w : List (UnitsOf d)) (ok : state polarity w = 1)
    (i : Fin d) : |cartan (liftWord hd w) i| ≤ toll totalCost w := by
  let b := toll stepCost w
  have nb : 0 ≤ b := List.sum_nonneg (by
    intro u hu
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    exact step_nonneg x)
  have up (j : Fin d) : cartan (liftWord hd w) j ≤ b := by
    rw [cartan_word hd w ok,neutral_logs _ (raw_inj w)]
    exact (sub_le_iff_le_add.mpr (by
      unfold b
      linarith only [upper_logs (rankD d) (raw_inj w) j,bound_top hd w,
        neg_le_abs (removeLog (raw w))]))
  have sum : ∑ j, cartan (liftWord hd w) j = 0 := by
    have pos : Function.Injective (neutral (raw w)) := scalar_injective (raw_inj w) (Real.exp_pos (-removeLog (raw w))).ne'
    have det := (liftWord hd w).property
    rw [lift_positive _ _ ok,coord_det] at det
    rw [cartan_word hd w ok,logs_sum (rankD d) pos,det,abs_one,Real.log_one]
  have low := lower_by_sum _ up i
  rw [sum] at low
  rw [step_total]
  change _ ≤ ((d:ℝ)+1)*b
  have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) nb
  rw [add_mul,one_mul]
  exact abs_le.mpr ⟨by linarith only [low,nb], by linarith only [up i,hmul]⟩

end Critical.Returns
