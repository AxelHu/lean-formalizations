import FJSites

noncomputable section
namespace FlatJets.Sites

/-- Allow a displacement in the first coordinate and a later change in
    the required sum. Both budgets are expressed in units of 1/32. -/
def Clear (x : ℝ) : Prop :=
  ∀ z : ℤ, Target z → ∀ a : ℤ, (1/2 : ℝ) ≤ |x - ((z + 32*a : ℤ) : ℝ)|

theorem Free.complement {b : ℝ} {t : ℤ} (h : Free b t) (c : ℤ) {d l : ℝ}
    (he : |d| + |l| ≤ 1/2) :
    Clear (b + d - (((t + 32*c : ℤ) : ℝ) + l)) := by
  intro z hz a
  have h0 := h z hz (c+a)
  push_cast at h0 ⊢
  rw [le_abs] at h0 ⊢
  rcases h0 with hj | hj
  · left
    linarith [neg_le_abs d, le_abs_self l]
  · right
    linarith [le_abs_self d, neg_le_abs l]

lemma Safe.clear {t : ℤ} (ht : Safe t) (c : ℤ) :
    Clear ((t + 32*c : ℤ) : ℝ) := by
  intro z hz a
  have h := safe_distance ht hz (a-c)
  push_cast at h ⊢
  rw [le_abs] at h ⊢
  rcases h with hj | hj
  · left
    linarith
  · right
    linarith

/-- The two phases are chosen before the variable data. -/
theorem placement (b : ℝ) :
    ∃ t r : ℤ, Target t ∧ Safe r ∧
    ∀ c : ℤ, ∀ d l : ℝ, |d| + |l| ≤ 1/2 →
      Clear (b + d - (((t + 32*c : ℤ) : ℝ) + l)) ∧
      Clear ((r + 32*c : ℤ) : ℝ) ∧ Clear (b + d - ((r + 32*c : ℤ) : ℝ)) := by
  obtain ⟨t, ht, ha⟩ := target_choice b
  obtain ⟨r, hr, hb⟩ := safe_choice b
  refine ⟨t, r, ht, hr, ?_⟩
  intro c d l he
  refine ⟨ha.complement c he, hr.clear c, ?_⟩
  simpa only [add_zero] using
    hb.complement (d := d) (l := 0) c (by rw [abs_zero]; linarith [abs_nonneg l])

end FlatJets.Sites
