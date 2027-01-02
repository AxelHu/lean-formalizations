module
public import WeightBlocks.Triads

/-!
# Prefix gains for integer counts with an arbitrary real offset
The child obstruction is the distance from the expected count to the integers.
-/

@[expose] public section
namespace WeightBlocks
noncomputable section

def gap (x : ℝ) : ℝ := |x - round x|

def charge (θ : ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, gap (3 ^ i * θ)

def score (x : ℝ) : ℝ := (3 * x - |x|) / 2

def benefit {h : ℕ} (t : Triad h) (θ : ℝ) : ℝ :=
  peak θ t.first + peak θ t.second + peak θ t.third

theorem child_step {a b c d v : ℝ} (ha : d ≤ |a|) (hc : d ≤ |c|)
    (hv : score b + 2*a + c ≤ v)
    (hs : 0 ≤ a ∧ 0 ≤ b ∨ b ≤ 0 ∧ c ≤ 0) :
    score (a+b+c) + d ≤ v := by
  unfold score at hv ⊢
  rcases hs with ⟨ha',hb⟩ | ⟨hb,hc'⟩
  · rw [abs_of_nonneg ha'] at ha
    rw [abs_of_nonneg hb] at hv
    linarith only [hv, ha, le_abs_self (a+b+c)]
  · rw [abs_of_nonpos hc'] at hc
    rw [abs_of_nonpos hb] at hv
    linarith only [hv, hc, neg_le_abs (a+b+c)]

theorem cyclic_step {a b c d v : ℝ}
    (ha : d ≤ |a|) (hb : d ≤ |b|) (hc : d ≤ |c|)
    (h₁ : score a + 2*c + b ≤ v)
    (h₂ : score b + 2*a + c ≤ v)
    (h₃ : score c + 2*b + a ≤ v) :
    score (a+b+c) + d ≤ v := by
  have sub₁ (hs : 0 ≤ c ∧ 0 ≤ a ∨ a ≤ 0 ∧ b ≤ 0) := child_step hc hb h₁ hs
  have sub₂ (hs : 0 ≤ a ∧ 0 ≤ b ∨ b ≤ 0 ∧ c ≤ 0) := child_step ha hc h₂ hs
  have sub₃ (hs : 0 ≤ b ∧ 0 ≤ c ∨ c ≤ 0 ∧ a ≤ 0) := child_step hb ha h₃ hs
  rw [show c+a+b = a+b+c by ring] at sub₁
  rw [show b+c+a = a+b+c by ring] at sub₃
  rcases le_total 0 a with pa|na <;> rcases le_total 0 b with pb|nb <;>
    rcases le_total 0 c with pc|nc <;> first
    | exact sub₁ (.inl ⟨by assumption, by assumption⟩)
    | exact sub₁ (.inr ⟨by assumption, by assumption⟩)
    | exact sub₂ (.inl ⟨by assumption, by assumption⟩)
    | exact sub₂ (.inr ⟨by assumption, by assumption⟩)
    | exact sub₃ (.inl ⟨by assumption, by assumption⟩)
    | exact sub₃ (.inr ⟨by assumption, by assumption⟩)

theorem triad_gap {h : ℕ} (t : Triad h) (θ : ℝ) :
    gap (3^h * θ) ≤ |gain θ t.first| := by
  rw [gap, gain, t.length_first, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [Int.cast_natCast] using round_le ((3:ℝ)^h * θ) (t.first.sum : ℤ)

theorem prefix_gain {h : ℕ} (t : Triad h) (θ : ℝ) :
    score (gain θ t.first) + charge θ h ≤ benefit t θ := by
  induction t with
  | leaf x =>
    simp only [score, gain, benefit, charge, Triad.first, Triad.second, Triad.third,
      peak, List.length_singleton, Nat.cast_one, List.sum_singleton, one_mul,
      Finset.range_zero, Finset.sum_empty, add_zero]
    linarith only [le_abs_self (θ-x), le_max_left (0:ℝ) (θ-x), le_max_right (0:ℝ) (θ-x)]
  | @fork h a b c ha hb hc =>
    rw [charge, Finset.sum_range_succ, ← charge, Triad.first, gain_append, gain_append,
      add_comm (charge θ h), ← add_assoc, ← le_sub_iff_add_le]
    apply cyclic_step (triad_gap a θ) (triad_gap b θ) (triad_gap c θ)
    · have f := start_scan θ a.first b.first c.first
      have s := end_scan θ b.second c.second a.second
      have t := through θ c.third a.third b.third
      rw [gain_perm b.second_perm, gain_perm c.second_perm] at s
      rw [gain_perm c.third_perm] at t
      simp only [benefit, Triad.first, Triad.second, Triad.third] at ha ⊢
      linarith only [ha, f, s, t]
    · have f := through θ a.first b.first c.first
      have s := start_scan θ b.second c.second a.second
      have t := end_scan θ c.third a.third b.third
      rw [gain_perm c.third_perm, gain_perm a.third_perm] at t
      simp only [benefit, Triad.first, Triad.second, Triad.third] at hb ⊢
      linarith only [hb, f, s, t]
    · have f := end_scan θ a.first b.first c.first
      have s := through θ b.second c.second a.second
      have t := start_scan θ c.third a.third b.third
      rw [gain_perm b.second_perm] at s
      simp only [benefit, Triad.first, Triad.second, Triad.third] at hc ⊢
      linarith only [hc, f, s, t]

end
end WeightBlocks
