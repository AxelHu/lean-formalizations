import WHSelection

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real
namespace Selection

lemma split_constants (B : ℕ → ℕ → ℝ) (hb : ∀ m l, 0 < B m l) :
    ∃ D E : ℕ → ℝ, (∀ m, 0 < D m) ∧ (∀ l, 0 < E l) ∧
      ∀ m l, B m l ≤ D m * E l := by
  let D m := 1 + ∑ l ∈ range (m+1), B m l
  let E l := 1 + ∑ m ∈ range (l+1), B m l
  have hd (m) : 1 ≤ D m :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => (hb _ _).le)
  have he (l) : 1 ≤ E l :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => (hb _ _).le)
  refine ⟨D,E,fun m => one_pos.trans_le (hd m),fun l => one_pos.trans_le (he l),?_⟩
  intro m l
  rcases le_total l m with h|h
  · apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans (hd m)) (he l))
    exact (single_le_sum (f := B m) (fun _ _ => (hb _ _).le)
      (mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one)
  apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans (he l)) (hd m))
  exact (single_le_sum (f := fun i => B i l) (fun _ _ => (hb _ _).le)
    (mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one)

/-- Each row is bounded by each column with its own constant.
    One intermediate profile suffices for all rows and columns. -/
theorem interpolate {p q : ℕ → ℕ → ℝ} (hq : ∀ l k, 0 ≤ q l k)
    (hp : ∀ m l, ∃ b : ℝ, 0 < b ∧ ∀ k, p m k ≤ b * q l k) :
    ∃ P : ℕ → ℝ, (∀ m, ∃ b : ℝ, 0 < b ∧ ∀ k, p m k ≤ b * P k) ∧
      ∀ l, ∃ b : ℝ, 0 < b ∧ ∀ k, P k ≤ b * q l k := by
  choose B hb hm using hp
  obtain ⟨D,E,hd,he,h⟩ := split_constants B hb
  let A (k m : ℕ) := p m k / D m
  have hA (k m l) : A k m ≤ E l * q l k := by
    apply (div_le_iff₀' (hd m)).mpr
    rw [← mul_assoc]
    exact (hm m l k).trans (mul_le_mul_of_nonneg_right (h m l) (hq l k))
  have hfin (k) : BddAbove (Set.range (A k)) := by
    refine ⟨E 0 * q 0 k,?_⟩
    rintro _ ⟨m,rfl⟩
    exact hA k m 0
  refine ⟨fun k => ⨆ m, A k m,?_,?_⟩
  · exact fun m => ⟨D m,hd m,fun k => (div_le_iff₀' (hd m)).mp (le_ciSup (hfin k) m)⟩
  exact fun l => ⟨E l,he l,fun k => ciSup_le (fun m => hA k m l)⟩

/-- Simultaneous diagonal selection for an arbitrary countable
    family of profiles, including profiles with vanishing entries. -/
theorem common_weight (A : ℕ → Weight) (hA : Nested A) {p : ℕ → ℕ → ℝ}
    (hp : ∀ m l, Smaller (p m) (A l).L) :
    ∃ U : Weight, (∀ l, Smaller U.M (A l).M) ∧
      ∀ m, ∃ C : ℝ, 0 < C ∧ ∀ k, p m k ≤ C * (2 * exp 2)^k * U.L k := by
  let q (i k : ℕ) := (1/scale (Nat.unpair i).2)^k * (A (Nat.unpair i).1).L k
  have hq (i k) : 0 ≤ q i k :=
    mul_nonneg (pow_nonneg (one_div_pos.mpr (scale_pos _)).le _) ((A _).L_pos _).le
  have h (m i) : ∃ b : ℝ, 0 < b ∧ ∀ k, p m k ≤ b * q i k := by
    let l := (Nat.unpair i).1
    let a := 1 / scale (Nat.unpair i).2
    have ha : 0 < a := one_div_pos.mpr (scale_pos _)
    have he : ∀ᶠ k in atTop, p m k ≤ 1 * a^k * (A l).L k := by
      simpa only [one_mul] using hp m l a ha
    obtain ⟨b,hb,hb'⟩ := full_bound (A l).L_pos ha one_pos he
    exact ⟨b,hb,fun k => (hb' k).trans_eq (mul_assoc _ _ _)⟩
  obtain ⟨P,hP,hP'⟩ := interpolate hq h
  have hsmall (l) : Smaller P (A l).L := by
    intro b hb
    obtain ⟨n,hn⟩ := exists_nat_gt (1/b)
    have hlt : 1 / scale n < b := by
      rw [div_lt_iff₀ (scale_pos n), mul_comm, ← div_lt_iff₀ hb]
      unfold scale
      linarith
    obtain ⟨c,_,hc⟩ := hP' (Nat.pair l n)
    simp only [q, Nat.unpair_pair, ← mul_assoc] at hc
    exact geometric_absorb (one_div_pos.mpr (scale_pos n)) hlt
      (fun k => ((A l).L_pos k).le) hc
  obtain ⟨U,hU,c,hc,hc'⟩ := select_weight A hA hsmall
  refine ⟨U,hU,?_⟩
  intro m
  obtain ⟨d,hd,hd'⟩ := hP m
  refine ⟨d*c,mul_pos hd hc,?_⟩
  intro k
  apply (hd' k).trans
  rw [mul_assoc d, mul_assoc d]
  exact mul_le_mul_of_nonneg_left (hc' k) hd.le

end Selection

end MixedWhitney
