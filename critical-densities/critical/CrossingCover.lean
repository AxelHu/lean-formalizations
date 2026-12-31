import CoverCharge

/-! A finite affordable cover exactly equal to the crossing event. -/
noncomputable section
namespace Critical.Cantor.Walk
open Tree Real MeasureTheory

variable {K : Set Point} {p : ℝ}

theorem price_union (s t : Finset Path) : price (s ∪ t) ≤ price s + price t := by
  have a : price (s ∪ t) + price (s ∩ t) = price s + price t := Finset.sum_union_inter
  have b : 0 ≤ ∑ w ∈ s ∩ t, size w := Finset.sum_nonneg fun w _ => (size_pos w).le
  unfold price at *
  linarith only [a,b]

theorem take_now (k : Attractor K) (h : Range p) (H : ℝ) (n : ℕ) (u : Path)
    (stop : H ≤ excess p u) :
    ∃ s : Finset Path, ByDepth (u.length+n) s ∧
      price s ≤ exp (-H) * mass p u ∧ covered K s = hitSet K p H n u := by
  refine ⟨{u},?_,?_,?_⟩
  · intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact Nat.le_add_right _ _
  · rw [price,Finset.sum_singleton]
    rw [← log_le_log_iff (size_pos _) (mul_pos (exp_pos _) (h.mass_pos _)),
      log_mul (exp_pos _).ne' (h.mass_pos _).ne',log_exp]
    unfold excess at stop
    linarith
  · rw [hit_now k n stop]
    simp [covered]

theorem crossing_cover (k : Attractor K) (h : Range p) (H : ℝ) (n : ℕ) (u : Path) :
    ∃ s : Finset Path, ByDepth (u.length+n) s ∧
      price s ≤ exp (-H) * mass p u ∧ covered K s = hitSet K p H n u := by
  induction n generalizing u with
  | zero =>
    rcases lt_or_ge (excess p u) H with go|stop
    · refine ⟨∅,by simp [ByDepth],?_,?_⟩
      · simpa only [price,Finset.sum_empty] using (mul_pos (exp_pos (-H)) (h.mass_pos u)).le
      · simp [covered,hit_none go]
    · exact take_now k h H _ u stop
  | succ n ih =>
    rcases lt_or_ge (excess p u) H with go|stop
    · obtain ⟨s,d,l,e⟩ := ih (u++[false])
      obtain ⟨t,f,r,g⟩ := ih (u++[true])
      refine ⟨s ∪ t,?_,?_,?_⟩
      · intro w hw
        rcases Finset.mem_union.mp hw with hs|ht
        · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d w hs
        · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using f w ht
      · apply (price_union s t).trans
        rw [mass_append,mass_one,weight] at l r
        simp only [Bool.false_eq_true,↓reduceIte] at l r
        linarith only [l,r]
      · rw [hit_next go,← e,← g]
        ext x
        simp only [covered_iff,Finset.mem_union,Set.mem_union]
        aesop
    · exact take_now k h H _ u stop

end Critical.Cantor.Walk
