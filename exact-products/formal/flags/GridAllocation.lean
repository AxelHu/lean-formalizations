import JointGrid

/-!
Assign each internal cross increment to one or both arrays. An
external increment can be missing only when the cutoff has passed
the left end of the opposite interval. The estimate is valid for
arbitrary, even discontinuous, cutoffs.
-/

noncomputable section
namespace FlagRecovery.Lag
open Finset

variable (h : Grid) (cut : ℕ → ℕ) (a b c d : ℕ)

def assigned (i j : ℕ) : ℝ :=
  if j < cut i then cross h i j else 0

def bill : ℝ := ∑ i ∈ Ico a b, dx h i (cut i)

def lost : ℝ :=
  ∑ i ∈ Ico a b, if cut i < c then dx h i 0 else 0

theorem one_row (p : Positive h) (nn : ∀ i j, 0 ≤ dx h i j) (i : ℕ) :
    dx h i (cut i) + (∑ j ∈ Ico c d, assigned h cut i j) ≤
      dx h i c + (if cut i < c then dx h i 0 else 0) := by
  by_cases short : cut i < c
  · have empty : (∑ j ∈ Ico c d, assigned h cut i j) = 0 := by
      apply sum_eq_zero
      intro j hj
      have le : cut i ≤ j := short.le.trans (mem_Ico.mp hj).1
      exact if_neg (not_lt_of_ge le)
    rw [empty,if_pos short,add_zero]
    exact (p.decreasing i (Nat.zero_le _)).trans (le_add_of_nonneg_left (nn i c))
  have bound : c ≤ cut i := le_of_not_gt short
  have sub : (Ico c d).filter (fun j => j < cut i) ⊆ Ico c (cut i) := by
    intro j hj
    obtain ⟨m,l⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨(mem_Ico.mp m).1,l⟩
  have estimate := sum_le_sum_of_subset_of_nonneg sub (f := cross h i)
    (fun j _ _ => p i j)
  rw [band h i bound] at estimate
  rw [if_neg short,add_zero]
  unfold assigned
  rw [← sum_filter]
  linarith only [estimate]

theorem rows (p : Positive h) (nn : ∀ i j, 0 ≤ dx h i j) (ab : a ≤ b) :
    bill h cut a b + (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, assigned h cut i j) ≤
      (h b c - h a c) + lost h cut a b c := by
  unfold bill lost
  rw [← sum_Ico_sub (fun i => h i c) ab,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => one_row h cut c d p nn i

def covers (f g : ℕ → ℕ) : Prop :=
  ∀ i ∈ Ico a b, ∀ j ∈ Ico c d, j < f i ∨ i < g j

theorem enough (p : Positive h) (ab : a ≤ b) (cd : c ≤ d) (f g : ℕ → ℕ)
    (cover : covers a b c d f g) :
    (h b c - h a c) - (h b d - h a d) ≤
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, assigned h f i j) +
      (∑ j ∈ Ico c d, ∑ i ∈ Ico a b, assigned (flip h) g j i) := by
  rw [← sum_Ico_sub (fun i => h i c) ab,← sum_Ico_sub (fun i => h i d) ab,
    ← sum_sub_distrib,sum_comm (s := Ico c d) (t := Ico a b),← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  change dx h i c - dx h i d ≤ _
  rw [← band h i cd,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  unfold assigned
  rw [cross_flip]
  have nn := p i j
  rcases cover i hi j hj with first | second
  · rw [if_pos first]
    split <;> linarith
  rw [if_pos second]
  split <;> linarith

theorem allocate (p : Positive h) (nx : ∀ i j, 0 ≤ dx h i j)
    (ny : ∀ i j, 0 ≤ dx (flip h) i j) (ab : a ≤ b) (cd : c ≤ d)
    (f g : ℕ → ℕ) (cover : covers a b c d f g) :
    bill h f a b + bill (flip h) g c d ≤
      h b d - h a c + lost h f a b c + lost (flip h) g c d a := by
  have x := rows h f a b c d p nx ab
  have y := rows (flip h) g c d a b p.flip ny cd
  have both := enough h a b c d p ab cd f g cover
  change _ ≤ (h a d - h a c) + _ at y
  linarith only [x,y,both]

end FlagRecovery.Lag
