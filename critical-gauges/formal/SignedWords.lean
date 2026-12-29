import RealNormalize

/-! The normalized-word map is continuous on each pair of sign components.
On the negative component its unused value is set to the identity. -/
noncomputable section
open MeasureTheory Filter Topology Module
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Selected.Spectral Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ}
open FlagRecovery.Barrier

def polarity (v : UnitsOf d) : ℤˣ := if 0 < v.val.det then 1 else -1

def raw (w : List (UnitsOf d)) := Passage.cylinder Subtype.val w

theorem raw_inj (w : List (UnitsOf d)) : Function.Injective (raw w) := by
  rw [raw,cylinder_reverse]
  exact prod_inj (fun i => i.property) _

theorem raw_prod (a b : List (UnitsOf d)) : raw (a++b) = raw a * raw b := by
  simp [raw,Passage.cylinder]

theorem polarity_cont : Continuous (polarity (d := d)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have c : Continuous (fun v : UnitsOf d => v.val.det) :=
    ContinuousLinearMap.continuous_det.comp continuous_subtype_val
  rcases (abs_pos.mp (determinant_positive x.property)).lt_or_gt with neg|pos
  · apply (continuousAt_const (y := (-1 : ℤˣ))).congr
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds neg)] with y hy
    exact (if_neg (not_lt.mpr hy.le) : polarity y = -1).symm
  · apply (continuousAt_const (y := (1 : ℤˣ))).congr
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds pos)] with y hy
    exact (if_pos hy : polarity y = 1).symm

theorem state_order (w : List (UnitsOf d)) :
    state polarity w = if 0 < (raw w).det then 1 else -1 := by
  induction w with
  | nil =>
    have e : raw ([] : List (UnitsOf d)) = 1 := rfl
    simp [state,e,det_identity]
  | cons x w ih =>
    have e : raw (x::w) = x.val * raw w := List.prod_cons
    rw [show x::w = [x]++w by rfl,state_append,ih]
    rw [show state polarity [x] = polarity x by simp [state],List.singleton_append]
    rw [e,det_mul_op,polarity]
    rcases (abs_pos.mp (determinant_positive x.property)).lt_or_gt with n|p <;>
      rcases (abs_pos.mp (determinant_positive (raw_inj w))).lt_or_gt with m|l
    · simp [n.not_gt,m.not_gt,mul_pos_of_neg_of_neg n m]
    · simp [n.not_gt,l,(mul_neg_of_neg_of_pos n l).not_gt]
    · simp [p,m.not_gt,(mul_neg_of_pos_of_neg p m).not_gt]
    · simp [p,l,mul_pos p l]

def liftWord (hd : 0 < d) (w : List (UnitsOf d)) : SLg (Fin d) :=
  if h : 0 < (raw w).det then
    ⟨coordinates (neutral (raw w)),neutral_det hd _ h⟩
  else 1

theorem lift_positive (hd : 0 < d) (w : List (UnitsOf d)) (ok : state polarity w = 1) :
    (liftWord hd w).val = coordinates (neutral (raw w)) := by
  rw [state_order] at ok
  have pos : 0 < (raw w).det := by
    by_contra n
    rw [if_neg n] at ok
    exact (by decide : (-1:ℤˣ) ≠ 1) ok
  rw [liftWord,dif_pos pos]

theorem lift_empty (hd : 0 < d) : liftWord hd [] = 1 := by
  apply Subtype.ext
  rw [lift_positive hd _ (by simp [state])]
  have e : raw ([] : List (UnitsOf d)) = 1 := rfl
  simp [e,neutral,removeLog,det_identity,coord_one]

theorem lift_append (hd : 0 < d) (a b : List (UnitsOf d))
    (ha : state polarity a = 1) (hb : state polarity b = 1) :
    liftWord hd (a++b) = liftWord hd a * liftWord hd b := by
  apply Subtype.ext
  rw [lift_positive hd _ (by rw [state_append,ha,hb,mul_one]),
    Matrix.SpecialLinearGroup.coe_mul,lift_positive hd _ ha,lift_positive hd _ hb,
    raw_prod,neutral_mul (raw_inj a) (raw_inj b),coord_mul]

end Critical.Returns
