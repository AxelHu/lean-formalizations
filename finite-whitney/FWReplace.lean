import FWEnvelope

noncomputable section
open Polynomial
namespace FiniteWhitney

theorem allDist_add (y : ℝ) (T R : Multiset ℝ) :
    allDist y (T+R) = allDist y T * allDist y R := by
  simp [allDist, Multiset.map_add]

theorem allDist_nsmul (y : ℝ) (L : ℕ) (R : Multiset ℝ) :
    allDist y (L • R) = allDist y R ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [succ_nsmul, allDist_add, ih, pow_succ]

theorem allDist_unit {y : ℝ} {S : Multiset ℝ} (h : ∀ z ∈ S, |y-z| ≤ 1) :
    allDist y S ≤ 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    rw [allDist_cons]
    exact (mul_le_of_le_one_left (allDist_nonneg y S)
      (h z (Multiset.mem_cons_self ..))).trans
      (ih (fun k hk => h k (Multiset.mem_cons.mpr (.inr hk))))

/-- Extra copies are harmless for upper bounds, even with a deletion list. -/
theorem reduce_extra {y : ℝ} {S D W : Multiset ℝ} (he : S ≤ D+W)
    (hu : ∀ z ∈ W, |y-z| ≤ 1) :
    ∃ T V : Multiset ℝ, T+V = S ∧ T.card ≤ D.card ∧ allDist y W ≤ allDist y V := by
  have hV : S-D ≤ W := Multiset.sub_le_iff_le_add.mpr (add_comm D W ▸ he)
  have hS := Multiset.sub_le_self S D
  have hT : S-(S-D) ≤ D := Multiset.sub_le_iff_le_add.mpr
    (by rw [add_comm]; exact Multiset.le_iff_count.mpr (by
      intro x; simp only [Multiset.count_add,Multiset.count_sub]; omega))
  refine ⟨S-(S-D), S-D, Multiset.sub_add_cancel hS, Multiset.card_le_card hT, ?_⟩
  obtain ⟨Z,hZ⟩ := Multiset.le_iff_exists_add.mp hV
  rw [hZ, allDist_add]
  exact mul_le_of_le_one_right (allDist_nonneg _ _) (allDist_unit (fun z hz =>
    hu z (hZ.symm ▸ (Multiset.mem_add.mpr (Or.inr hz) : z ∈ (S-D)+Z))))

/-- Reinsert the original near sites, spending a factor at most two
per occurrence and not increasing the number of deletions. -/
theorem uncenter {a y : ℝ} {T R D W : Multiset ℝ}
    (h : ∀ z ∈ T, |y-a| ≤ 2*|y-z|)
    (he : D + W = Multiset.replicate T.card a + R) :
    ∃ B V : Multiset ℝ, B+V = T+R ∧ B.card = D.card ∧
      allDist y W ≤ 2^T.card * allDist y V := by
  induction T using Multiset.induction_on generalizing D W with
  | empty => exact ⟨D,W,by simpa using he,rfl,by simp⟩
  | cons z T ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    have ht (k) (hk : k ∈ T) := h k (Multiset.mem_cons.mpr (Or.inr hk))
    rw [Multiset.card_cons, Multiset.replicate_succ, Multiset.cons_add] at he
    have ha : a ∈ D+W := by rw [he]; exact Multiset.mem_cons_self ..
    rcases Multiset.mem_add.mp ha with hD | hW
    · obtain ⟨D',rfl⟩ := Multiset.exists_cons_of_mem hD
      rw [Multiset.cons_add, Multiset.cons_inj_right] at he
      obtain ⟨B,V,hb,hc,hv⟩ := ih ht he
      refine ⟨z ::ₘ B,V,by rw [Multiset.cons_add, hb, Multiset.cons_add],
        by rw [Multiset.card_cons,Multiset.card_cons,hc], ?_⟩
      rw [Multiset.card_cons,pow_succ, mul_assoc]
      exact hv.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (allDist_nonneg _ _) (by norm_num)) (by positivity))
    · obtain ⟨W',rfl⟩ := Multiset.exists_cons_of_mem hW
      rw [Multiset.add_cons, Multiset.cons_inj_right] at he
      obtain ⟨B,V,hb,hc,hv⟩ := ih ht he
      refine ⟨B,z ::ₘ V, by rw [Multiset.add_cons,hb,Multiset.cons_add],hc,?_⟩
      rw [allDist_cons,allDist_cons,Multiset.card_cons,pow_succ']
      refine (mul_le_mul hz hv (allDist_nonneg _ _) (by positivity)).trans ?_
      exact le_of_eq (by ring)

end FiniteWhitney
