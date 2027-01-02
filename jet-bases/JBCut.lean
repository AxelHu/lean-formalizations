import JBWindows

noncomputable section
open Finset Filter Topology
namespace JetBases

/-- Erase entire jets at the first j+1 isolated nodes. This does
not alter the jet at the limit point. -/
def dropSites (F : Jet) (j : ℕ) : Jet :=
  ⟨F.origin, fun i k => if i ≤ j then 0 else F.site i k⟩

variable (R : Sites)

theorem drop_whitney {F : Jet} (h : Whitney R F) (j : ℕ) : Whitney R (dropSites F j) := by
  intro m
  obtain ⟨M, hM⟩ := h m
  have hm := hM.1
  have hr := pow_pos (R.pos j) m
  have hu := div_nonneg hm hr.le
  have hh : M ≤ M + M/R.r j^m := le_add_of_nonneg_right hu
  refine ⟨M+M/R.r j^m, hm.trans hh, fun k hk => (hM.2.1 k hk).trans hh, ?_⟩
  intro s hs k hk i
  have ht := hM.2.2 s hs k hk i
  have hp := pow_pos (R.pos i) (s-k)
  simp only [dropSites]
  split
  next hi =>
    have hp' : R.r j ^ m ≤ R.r i ^ (s-k) :=
      (pow_le_pow_left₀ (R.pos j).le (R.anti.antitone hi) m).trans
        (pow_le_pow_of_le_one (R.pos i).le (R.ltOne i).le (by omega))
    have hd : M ≤ M/R.r j^m * R.r i^(s-k) :=
      calc M = M/R.r j^m * R.r j^m := (div_mul_cancel₀ _ hr.ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_left hp' hu
    rw [add_mul, add_comm]
    apply (abs_sub_le _ (F.site i k) _).trans
    rw [zero_sub, abs_neg]
    exact add_le_add ((hM.point R (hk.trans hs) i).trans hd) ht
  next =>
    exact ht.trans (mul_le_mul_of_nonneg_right hh hp.le)

theorem drop_equal (A b j : ℕ) :
    ∀ i k, k ≤ b →
    (dropSites (polyJet R (probe R A (b+1) j)) j).site i k =
      (polyJet R (probe R A (b+1) j)).site i k := by
  intro i k hk
  change (if i ≤ j then 0 else _) = _
  split
  next hi => exact (vanishing_site R A _ _ hi (Nat.lt_succ_of_le hk)).symm
  next => rfl

theorem drop_small (A p j u : ℕ) (hu : u < A) :
    BoundedAt R (dropSites (polyJet R (probe R A p j)) j) u
      (3 * 4^A * R.r (j+1)^(A-u)) := by
  have hj := R.pos (j+1)
  have ht (i s k : ℕ) (hs : s ≤ A) :
      trunc (probe R A p j).coeff (R.r i) s k = 0 := by
    apply sum_eq_zero
    intro l hl
    rw [translateTerm, zero_coeff_probe R ((mem_range.mp hl).trans_le hs)]
    ring
  refine ⟨by positivity, ?_, ?_⟩
  · intro k hk
    simp only [dropSites, polyJet, zero_coeff_probe R (hk.trans_lt hu), abs_zero]
    positivity
  intro s hs k hk i
  have hi' := R.pos i
  simp only [dropSites, polyJet, ht i s k (hs.trans hu.le), sub_zero]
  split
  next => rw [abs_zero]; positivity
  next hi =>
    have hq := taylor_tail (envelope_probe R A p j) hi' (R.small i)
      (s := A) (k := k) (by omega)
    rw [ht i A k le_rfl, sub_zero] at hq
    refine hq.trans ?_
    rw [show A-k = (A-u)+(u-k) by omega, pow_add, ← mul_assoc]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hi'.le (R.anti.antitone (by omega : j+1 ≤ i)) _) (by positivity)
    · exact pow_le_pow_of_le_one hi'.le (R.ltOne i).le (by omega)
    all_goals positivity

end JetBases
