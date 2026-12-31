module
public import CommutingLifts.LieVerticesCountingExistence

/-!
# Probabilities as ratios of free-action counts
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin Actual

variable {n p b : ℕ} [hp : Fact p.Prime] {E T : Subgroup (Sn n)}

theorem free_actions_absent (T : Subgroup (Sn n)) (hn : 1 ≤ n) (hd : ¬ p^b ∣ n) :
    actionCount p b T (Letter n) = 0 := by
  let := letter_nonempty hn
  have hempty : stratum p T (Letter n) b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro U hU
    obtain ⟨hu,hb⟩ := mem_stratum.mp hU
    exact hd (order_dvd (lift_supported.mpr hu) ((lift_height p U).trans hb))
  rw [free_count,hempty,card_empty,zero_mul]

theorem hit_actions (T : Subgroup (Sn n)) (hn : 1 ≤ n)
    (hE : Supported E (Letter n) p) (hb : height p E = b) :
    (hit T E).card = actionCount p b T (Letter n) * centralOrder p n b := by
  let := letter_nonempty hn
  rw [hit_card T hE hb,normalizer_formula hE hb,free_count,← mul_assoc]

theorem hit_ratio (T : Subgroup (Sn n)) (hn : 1 ≤ n)
    (hE : Supported E (Letter n) p) (hb : height p E = b) :
    probability (hit T E) =
      (actionCount p b T (Letter n) : ℚ) / actionCount p b (Sn n) (Letter n) := by
  have hc : (centralOrder p n b : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (pow_pos (pow_pos hp.out.pos b) (n / p^b))
      (Nat.factorial_pos (n / p^b))).ne'
  rw [probability,hit_actions T hn hE hb,symmetric_card,← symmetric_free_count hn hE hb,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ hc]

theorem tail_ratio {ι : Type} [Fintype ι] {Q : ι → Subgroup T} (hn : 1 ≤ n)
    (h : Copies p (Letter n) Q (localSize p n)) (hs : ∀ i, Supported (Q i) (Letter n) p)
    (hd : p^b ∣ n) :
    (tailDimension p Q b : ℚ) / (n-1).factorial =
      (actionCount p b T (Letter n) : ℚ) / actionCount p b (Sn n) (Letter n) := by
  obtain ⟨E,hE,hb⟩ := stratum_exists hn hd
  rw [← tail_probability hn hE hb h hs,hit_ratio T hn hE hb]

end
end CommutingLifts.LieVertices.Counting
