import VisibleCosts

/-!
One budget pays for all coordinates. A second budget limits the
spend on flag coordinates. The list is sorted by increasing cost,
with either ordering at a tie.
-/

noncomputable section
namespace FlagRecovery.Joint
open MeasureTheory Set

structure Item where
  cost : ℝ
  pos : 0 < cost
  flag : Bool

def pay (x : Item) (j b : ℝ) : ℝ := min x.cost (if x.flag then min j b else j)

def extra (x : Item) (a : ℝ) : ℝ := if x.flag then a else 0

def value : List Item → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | x::l, j, b => pay x j b / x.cost +
      value l (j - pay x j b) (b - extra x (pay x j b))

def active (flag : Bool) : List Item → ℝ → ℝ
  | [], _ => 0
  | x::l, t =>
      (if x.flag = flag ∧ 0 ≤ t ∧ t*x.cost < 1 then x.cost else 0) + active flag l t

def information (l : List Item) (j b t : ℝ) :=
  min j (active false l t + min b (active true l t))

abbrev Ordered (l : List Item) := l.Pairwise (fun x y => x.cost ≤ y.cost)

variable {x : Item} {l : List Item} {j b t : ℝ}

theorem capacity (x : Item) (hj : 0 ≤ j) (hb : 0 ≤ b) :
    0 ≤ pay x j b ∧ pay x j b ≤ x.cost ∧
    0 ≤ j-pay x j b ∧ 0 ≤ b-extra x (pay x j b) := by
  unfold extra pay
  cases x.flag <;> simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
  · exact ⟨le_min x.pos.le hj, min_le_left _ _, sub_nonneg.mpr (min_le_right _ _), hb⟩
  · exact ⟨le_min x.pos.le (le_min hj hb), min_le_left _ _,
      sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)),
      sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem visible_nn (i : Bool) (l : List Item) (t : ℝ) : 0 ≤ active i l t := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [active]
    exact add_nonneg (by split <;> simp [x.pos.le]) ih

theorem past (i : Bool) (off : ∀ y ∈ l, ¬ (0 ≤ t ∧ t*y.cost < 1)) :
    active i l t = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [active,if_neg (fun h => off x List.mem_cons_self h.2),zero_add]
    exact ih fun v hv => off _ (List.mem_cons_of_mem x hv)

theorem split_point {a u : ℝ} (nonneg : 0 ≤ u) :
    min j (a+u) = min a j + min (j-min a j) u := by
  rcases le_total j a with e|e
  · rw [min_eq_right e, sub_self, min_eq_left nonneg, add_zero,
      min_eq_left (by linarith)]
  · rw [min_eq_left e]
    rcases le_total (j-a) u with p|p
    · rw [min_eq_left p, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right p, min_eq_right (by linarith)]

theorem split_flag {a p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let e := min a (min j b)
    min j (p+min b (a+q)) = e + min (j-e) (p+min (b-e) q) := by
  dsimp only
  rw [split_point (j := b) (a := a) hq]
  have h : min a (min j b) = min (min a b) j := by
    rw [min_comm j b,min_assoc]
  rw [h]
  have lo : 0 ≤ min (b-min a b) q := le_min (sub_nonneg.mpr (min_le_right _ _)) hq
  rcases le_total (min a b) j with full|cap
  · rw [min_eq_left full, add_left_comm p, split_point (add_nonneg hp lo), min_eq_left full]
  · have pos : 0 ≤ b-j := sub_nonneg.mpr (cap.trans (min_le_right _ _))
    rw [min_eq_right cap, sub_self, min_eq_left (add_nonneg hp (le_min pos hq)),
      add_zero, min_eq_left (by linarith)]

theorem step (o : Ordered (x::l)) (hj : 0 ≤ j) (hb : 0 ≤ b) :
    information (x::l) j b =
      fun t => Greedy.pulse x.cost (pay x j b) t +
        information l (j-pay x j b) (b-extra x (pay x j b)) t := by
  funext t
  have inside : t ∈ Ico 0 (1/x.cost) ↔ 0 ≤ t ∧ t*x.cost < 1 :=
    and_congr_right' (lt_div_iff₀ x.pos)
  obtain ⟨_, small, left, right⟩ := capacity x hj hb
  unfold information Greedy.pulse
  rw [active,active, min_eq_right small]
  by_cases h : 0 ≤ t ∧ t*x.cost < 1
  · rw [indicator_of_mem (inside.mpr h)]
    unfold pay extra
    cases x.flag
    · simp only [h, and_true, if_true, Bool.false_eq_true, if_false, zero_add, sub_zero,
        add_assoc]
      exact split_point (add_nonneg (visible_nn _ _ _) (le_min hb (visible_nn _ _ _)))
    · simp only [h, and_true, if_true, Bool.true_eq_false, if_false, zero_add]
      exact split_flag (visible_nn _ _ _) (visible_nn _ _ _)
  · have tail : ∀ y ∈ l, ¬ (0 ≤ t ∧ t*y.cost < 1) := by
      rintro y hy ⟨ht,vis⟩
      exact h ⟨ht, (mul_le_mul_of_nonneg_left ((List.pairwise_cons.mp o).1 y hy) ht).trans_lt vis⟩
    rw [indicator_of_notMem (mt inside.mp h)]
    simp only [h,and_false,if_false,past _ tail,zero_add,min_eq_right hb,
      min_eq_right hj,min_eq_right left,min_eq_right right]

theorem integral {l : List Item} (o : Ordered l) (hj : 0 ≤ j) (hb : 0 ≤ b) :
    Integrable (information l j b) ∧ (∫ t, information l j b t) = value l j b := by
  induction l generalizing j b with
  | nil =>
    have zero : information [] j b = (fun _ => 0) := by
      funext t
      simp only [information,active,zero_add,min_eq_right hb,min_eq_right hj]
    rw [zero,value]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | cons x l ih =>
    obtain ⟨_,small,left,right⟩ := capacity x hj hb
    obtain ⟨ia,ea⟩ := ih (List.pairwise_cons.mp o).2 left right
    obtain ⟨ip,ep⟩ := Greedy.pulse_value x.pos (pay x j b)
    rw [min_eq_right small] at ep
    rw [step o hj hb]
    exact ⟨ip.add ia,by rw [integral_add ip ia,ep,ea,value]⟩

end FlagRecovery.Joint
