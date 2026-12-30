import PriceDual

/-!
At each cut the greedy pivots span the columns up to the cut.
Thus every independent list has at most as many entries up to it.
This numerical condition also handles costs with multiplicities.
-/

noncomputable section
namespace FlagRecovery.Probe
open Greedy

def count (L : List ℝ) (x : ℝ) : ℕ := (L.filter (· ≤ x)).length

theorem count_cons (a x : ℝ) (L : List ℝ) :
    count (a::L) x = count L x + if a ≤ x then 1 else 0 := by
  by_cases h : a ≤ x <;> simp [count, h]

theorem above {L : List ℝ} {x : ℝ} (h : ∀ v ∈ L, x < v) : count L x = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [count_cons, if_neg (h _ List.mem_cons_self).not_ge,
      ih (fun v hv => h v (List.mem_cons_of_mem a hv)), Nat.add_zero]

theorem first_le {a b : ℝ} {L R : List ℝ} (m : Ordered (a::L))
    (dom : ∀ x, count (b::R) x ≤ count (a::L) x) : a ≤ b := by
  by_contra! bad
  have d := dom b
  have z : count (a::L) b = 0 := by
    apply above
    intro c hc
    rcases List.mem_cons.mp hc with rfl|h
    · exact bad
    exact bad.trans_le (m.head.2.1 c h)
  rw [z, count_cons, if_pos le_rfl] at d
  omega

theorem drop_pair {a b : ℝ} {L R : List ℝ} (m : Ordered (b::R))
    (dom : ∀ x, count (b::R) x ≤ count (a::L) x) (x : ℝ) : count R x ≤ count L x := by
  rcases le_or_gt b x with h|h
  · have d := dom x
    rw [count_cons, count_cons, if_pos h] at d
    split at d <;> omega
  have z := above (L := R) (x := x) (fun v hv => h.trans_le (m.head.2.1 v hv))
  exact z.le.trans (Nat.zero_le _)

theorem nonnegative (L : List ℝ) (t : ℝ) : 0 ≤ loss L t := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact add_nonneg (le_max_right _ _) ih

theorem dominance {L R : List ℝ} (h : Ordered L) (m : Ordered R)
    (dom : ∀ x, count R x ≤ count L x) (t : ℝ) : loss R t ≤ loss L t := by
  induction R generalizing L with
  | nil => exact nonnegative _ _
  | cons b R ih =>
    cases L with
    | nil =>
      have d := dom b
      rw [count_cons, if_pos le_rfl] at d
      exact False.elim (Nat.not_succ_le_zero _ d)
    | cons a L =>
      have ab := first_le h dom
      exact add_le_add (max_le_max (sub_le_sub_left ab t) le_rfl)
        (ih h.head.2.2 m.head.2.2 (drop_pair m dom))

theorem whole (R : List ℝ) (t : ℝ) : R.length*t - R.sum ≤ loss R t := by
  induction R with
  | nil => simp [loss]
  | cons b R ih =>
    rw [loss, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, le_max_left (t-b) 0]

theorem split_loss {K L : List ℝ} {t : ℝ} (lo : ∀ x ∈ K, x ≤ t)
    (hi : ∀ x ∈ L, t ≤ x) :
    loss (K ++ L) t = K.length*t - K.sum := by
  induction K with
  | nil => simp [loss_zero hi]
  | cons x K ih =>
    rw [List.cons_append, loss, max_eq_left (sub_nonneg.mpr (lo _ List.mem_cons_self)),
      ih (fun v hv => lo v (List.mem_cons_of_mem x hv)), List.length_cons,
      List.sum_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem supporting_cost {K L R : List ℝ} {t : ℝ}
    (h : Ordered (K ++ L)) (m : Ordered R) (dom : ∀ x, count R x ≤ count (K ++ L) x)
    (lo : ∀ x ∈ K, x ≤ t) (hi : ∀ x ∈ L, t ≤ x) :
    K.sum + ((R.length : ℝ) - K.length)*t ≤ R.sum := by
  have d := (whole R t).trans (dominance h m dom t)
  rw [split_loss lo hi] at d
  linarith only [d]

end FlagRecovery.Probe
