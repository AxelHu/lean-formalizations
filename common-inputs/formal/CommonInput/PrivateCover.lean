import CommonInput.Greedy
import CommonInput.CodeLength

/-! One deterministic partition works simultaneously against all private admissible covers. -/

noncomputable section

namespace CommonInput

namespace Cover

open Finset FlatIncidence.Bin

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The greedy cost is paid by joint information.  On observing the
pair (a,d) use code weight p(a) J(a) p(d) if a belongs to set d,
and zero otherwise. This gives the two information inequalities
of the proof in a single application of the log tangent. -/
theorem log_index {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1)
    (a : Ω → A) (d : Ω → D) (sets : D → Finset A)
    (member : ∀ x, a x ∈ sets (d x)) (j : A → ℕ) (pos : ∀ b, 1 ≤ j b)
    (cost : ∀ c, ∑ b ∈ sets c, mass w a b * (j b : ℝ) ≤ 1) :
    ∑ x, w x * Real.log (j (a x)) ≤
      label w a + label w d - label w (fun x => (a x, d x)) := by
  let q : A × D → ℝ := fun y => if y.1 ∈ sets y.2 then
    mass w a y.1 * (j y.1 : ℝ) * mass w d y.2 else 0
  have nonneg_a (b : A) : 0 ≤ mass w a b := sum_nonneg fun _ _ => (hw _).le
  have nonneg_d (b : D) : 0 ≤ mass w d b := sum_nonneg fun _ _ => (hw _).le
  have hq (y : A × D) : 0 ≤ q y := by
    unfold q
    split
    · exact mul_nonneg (mul_nonneg (nonneg_a _) (Nat.cast_nonneg _)) (nonneg_d _)
    · exact le_rfl
  have hpos (b : A) : (0 : ℝ) < j b :=
    Nat.cast_pos.mpr (show 0 < j b from pos b)
  have qpos (x : Ω) : 0 < q (a x,d x) := by
    simp only [q, if_pos (member x)]
    exact mul_pos (mul_pos (sampled_pos w hw a x) (hpos _)) (sampled_pos w hw d x)
  have sumq : ∑ y, q y ≤ 1 := by
    rw [Fintype.sum_prod_type_right]
    apply le_trans _ ((Fintype.sum_fiberwise d w).trans hn).le
    apply sum_le_sum
    intro c _
    calc
      _ = (∑ b ∈ sets c, mass w a b * (j b : ℝ)) * mass w d c := by
        simp only [q, ← sum_filter, sum_mul]
        have e : univ.filter (fun b => b ∈ sets c) = sets c := by ext; simp
        rw [e]
      _ ≤ mass w d c := mul_le_of_le_one_left (nonneg_d c) (cost c)
  have h := label_bound w hw hn (fun x => (a x,d x)) univ
    (fun _ => mem_univ _) q (fun y _ => hq y) qpos zero_lt_one sumq
  have e : entropy w (fun x => q (a x,d x)) =
      label w a + label w d - ∑ x, w x * Real.log (j (a x)) := by
    unfold label entropy
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have ha := sampled_pos w hw a x
    have hj := hpos (a x)
    simp only [q, if_pos (member x), Real.log_mul (mul_pos ha hj).ne'
      (sampled_pos w hw d x).ne', Real.log_mul ha.ne' hj.ne']
    ring
  rw [e, Real.log_one] at h
  linarith

/-- One partition of the support, depending only on the marginal
law and the hereditary admissibility test, for every private cover.
The finite sample space can be the positive support of a joint law.
Labels of the private cover may be redundant. -/
theorem greedy_partition [Nonempty A] (p : A → ℝ) (hp : ∀ a, 0 < p a)
    (hn : ∑ a, p a = 1) (ok : Finset A → Prop)
    (empty : ok ∅) (sing : ∀ a, ok {a}) (down : ∀ {C D}, C ⊆ D → ok D → ok C) :
    ∃ j : A → ℕ,
      (∀ a, 1 ≤ j a ∧ j a ≤ Fintype.card A) ∧
      (∀ i, ok (univ.filter fun a => j a = i)) ∧
      ∀ {Ω D : Type*} [Fintype Ω] [Fintype D] [DecidableEq D]
        (w : Ω → ℝ), (∀ x, 0 < w x) → ∑ x, w x = 1 →
        ∀ (a : Ω → A), mass w a = p →
        ∀ (d : Ω → D) (sets : D → Finset A),
          (∀ x, a x ∈ sets (d x)) → (∀ c, ok (sets c)) →
          label w (fun x => j (a x)) ≤ label w a + label w d -
            label w (fun x => (a x,d x)) + Real.log (harmonic (Fintype.card A)) := by
  obtain ⟨j, hj, rows, cost⟩ := schedule p hp ok empty sing down univ
  have bounds (b : A) : 1 ≤ j b ∧ j b ≤ Fintype.card A := hj b (mem_univ _)
  refine ⟨j, bounds, rows, ?_⟩
  intro Ω D _ _ _ w hw hw1 a ha d sets member admissible
  apply le_trans (index_cost w hw hw1 (fun x => j (a x)) Fintype.card_pos
    (fun x => bounds (a x)))
  apply add_le_add_left
  apply log_index w hw hw1 a d sets member j (fun b => (bounds b).1)
  intro c
  rw [ha, ← hn]
  exact cost _ (subset_univ _) (admissible c)

end Cover

end CommonInput
