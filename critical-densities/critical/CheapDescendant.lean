import ThinBudget

/-! The amount spent inside one cylinder can be made arbitrarily
small relative to its width by a bounded descent. -/
noncomputable section
namespace Critical.Cantor.Walk
open Tree Real

variable {p B : ℝ} {K : Set Point} {s : Finset Path} {n : ℕ}

theorem Centered.path_mass (c : Centered p) (u : Path) (i : Bool) :
    (1/8)*mass p u ≤ mass p (u++[i]) := by
  rw [mass_append,mass_one,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (c.1.mass_pos u).le
  cases i
  · change 1/8 ≤ 1-p
    linarith only [c.1.2]
  · exact c.bracket.1

theorem Centered.cheap_descendant (k : Attractor K) (c : Centered p) (b : 0 < B)
    (cost : price s ≤ exp (-B)) (l : ℕ) :
    ∃ (u : Path) (t : Finset Path), t ⊆ s ∧ Below u t ∧
      (1/8)^l ≤ mass p u ∧ price t ≤ exp (-B)*(5/6)^l*size u ∧
      cyl K u \ covered K t ⊆ (covered K s)ᶜ := by
  induction l with
  | zero =>
    refine ⟨[],s,Finset.Subset.refl _,?_,?_,?_,fun _ h => h.2⟩
    · intro w _
      exact ⟨w,rfl⟩
    · simp
    · simpa using cost
  | succ l ih =>
    obtain ⟨u,t,sub,below,lo,hi,left⟩ := ih
    have a : exp (-B)*(5/6)^l < 1 := by
      have v : (5/6:ℝ)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have e : exp (-B) < 1 := exp_lt_one_iff.mpr (by linarith)
      exact (mul_le_of_le_one_right (exp_pos _).le v).trans_lt e
    have rel : price t < size u :=
      hi.trans_lt (mul_lt_of_lt_one_left (size_pos u) a)
    obtain ⟨i,low⟩ := cheap_side (by positivity) hi
    obtain ⟨part,smaller⟩ := onSide_spec t u i
    refine ⟨u++[i],onSide t u i,Finset.Subset.trans smaller sub,part,?_,?_,
      (side_not_lost k below rel i).trans left⟩
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left lo (by norm_num)).trans (c.path_mass u i)
    · rw [pow_succ,← mul_assoc]
      exact low

end Critical.Cantor.Walk
