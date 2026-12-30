import VisibleCosts

/-!
The upper bound is a choice between the rank and a stopping cost
(together with a covering loss). The finite list of prices suffices.
-/

noncomputable section
namespace FlagRecovery.Greedy

def loss : List ℝ → ℝ → ℝ
  | [], _ => 0
  | v :: l, t => max (t-v) 0 + loss l t

theorem loss_zero {t : ℝ} {l : List ℝ} (low : ∀ v ∈ l, t ≤ v) :
    loss l t = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [loss, max_eq_right (sub_nonpos.mpr (low _ List.mem_cons_self)), zero_add]
    exact ih fun z hz => low _ (List.mem_cons_of_mem x hz)

theorem zero_value {l : List ℝ} (o : Ordered l) : value l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨pos, _, tail⟩ := o.head
    rw [value, min_eq_right pos.le, zero_div,
      max_eq_right (sub_nonpos.mpr pos.le), zero_add, ih tail]

theorem rank {l : List ℝ} {h : ℝ} (o : Ordered l) (paid : l.sum ≤ h) :
    value l h = l.length := by
  induction l generalizing h with
  | nil => simp [value]
  | cons v l ih =>
    obtain ⟨pos, _, tail⟩ := o.head
    rw [List.sum_cons] at paid
    have nn : 0 ≤ l.sum := List.sum_nonneg fun x hx => (tail.2 x hx).le
    have enough : v ≤ h := by linarith
    rw [value, min_eq_left enough, div_self pos.ne',
      max_eq_left (sub_nonneg.mpr enough), ih tail (by linarith : l.sum ≤ h-v),
      List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

theorem price {l : List ℝ} {h : ℝ} (o : Ordered l)
    (hp : 0 ≤ h) (strict : h < l.sum) :
    ∃ t ∈ l, value l h * t = h + loss l t := by
  induction l generalizing h with
  | nil => simp at strict; exact (not_lt_of_ge hp strict).elim
  | cons v l ih =>
    obtain ⟨pos, first, tail⟩ := o.head
    rw [List.sum_cons] at strict
    rcases le_total h v with low|high
    · refine ⟨v, List.mem_cons_self, ?_⟩
      rw [value, min_eq_right low, max_eq_right (sub_nonpos.mpr low),
        zero_value tail, add_zero, div_mul_cancel₀ h pos.ne',
        loss, sub_self, max_self, loss_zero first, zero_add, add_zero]
    · obtain ⟨t, mem, ep⟩ := ih tail (sub_nonneg.mpr high) (by linarith)
      refine ⟨t, List.mem_cons_of_mem v mem, ?_⟩
      rw [value, min_eq_left high, div_self pos.ne',
        max_eq_left (sub_nonneg.mpr high), add_mul, ep, loss,
        max_eq_left (sub_nonneg.mpr (first t mem))]
      linarith

theorem supporting {l : List ℝ} {h t : ℝ} (o : Ordered l)
    (hp : 0 ≤ h) : value l h * t ≤ h + loss l t := by
  induction l generalizing h with
  | nil => simpa [value, loss]
  | cons v l ih =>
    obtain ⟨pos, _, tail⟩ := o.head
    have aux := ih tail (h := max (h-v) 0) (le_max_right _ _)
    rw [value, add_mul, loss]
    have low := le_max_right (t-v) (0:ℝ)
    have high := le_max_left (t-v) (0:ℝ)
    rcases le_total v h with full|part
    · rw [min_eq_left full, div_self pos.ne', one_mul]
      rw [max_eq_left (sub_nonneg.mpr full)] at aux ⊢
      linarith
    · rw [min_eq_right part, div_mul_eq_mul_div]
      rw [max_eq_right (sub_nonpos.mpr part)] at aux ⊢
      have step : h * t / v ≤ h + max (t-v) 0 := by
        rw [div_le_iff₀ pos]
        have a := mul_le_mul_of_nonneg_left high hp
        have b := mul_le_mul_of_nonneg_right part low
        nlinarith
      linarith

theorem cap {l : List ℝ} (o : Ordered l) (h : ℝ) :
    value l h ≤ l.length := by
  induction l generalizing h with
  | nil => simp [value]
  | cons v l ih =>
    obtain ⟨pos, _, tail⟩ := o.head
    rw [value, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (l.length : ℝ)]
    exact add_le_add ((div_le_one pos).mpr (min_le_left _ _)) (ih tail _)

def bounds (l : List ℝ) (h : ℝ) : Set ℝ :=
  insert (l.length : ℝ) ((fun t => (h + loss l t)/t) '' {t | t ∈ l})

/-- Integral of the information profile = best stopping estimate.
The rank is a separate option, so the empty list is covered. -/
theorem exact_dual {l : List ℝ} {h : ℝ} (o : Ordered l) (hp : 0 ≤ h) :
    IsLeast (bounds l h) (∫ t, min h (active l t)) := by
  rw [(integral_value o hp).2]
  constructor
  · rcases lt_or_ge h l.sum with small|big
    · obtain ⟨t, mem, eq⟩ := price o hp small
      exact Set.mem_insert_of_mem _ ⟨t, mem, ((eq_div_iff (o.2 t mem).ne').mpr eq).symm⟩
    · rw [rank o big]; exact Set.mem_insert _ _
  · rintro x (rfl | ⟨t, mem, rfl⟩)
    · exact cap o h
    · exact (le_div_iff₀ (o.2 t mem)).mpr (supporting o hp)

end FlagRecovery.Greedy
