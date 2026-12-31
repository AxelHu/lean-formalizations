import WordComponents.Mask

/-! A first differing hidden block dominates its entire remaining tail.
The transfer between the two choices can be arbitrarily small. -/

noncomputable section
namespace WordComponents
open Real Filter
open scoped Topology Polynomial
variable {m n : ℕ} {x : ℝ} {Z : Region}

def second (x : ℝ) (w : PairWord n) := val (bitsPoly w.2) x

theorem second_cat (x : ℝ) (u : PairWord m) (v : PairWord n) :
    second x (cat u v) = second x u + x^m * second x v := by
  simp only [second,cat,append_poly,val,map_add,map_mul,map_pow,Polynomial.aeval_X]

theorem two_place {s t b D : ℝ} (hs : s = 0 ∨ |s| = D)
    (hD : 0 < D) (hb : 0 < b) (hl : 2*b < 1) (ht : |t| ≤ 2*D) :
    |s + b*t| ≤ 2*D ∧ (s + b*t = 0 → s = 0 ∧ t = 0) := by
  have h₁ : |s| ≤ D := by
    rcases hs with h|h
    · rw [h,abs_zero]; exact hD.le
    · exact h.le
  have h₂ : |b*t| < D := by
    rw [abs_mul,abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left ht hb.le).trans_lt
      (by nlinarith [mul_lt_mul_of_pos_right hl hD])
  constructor
  · linarith [abs_add_le s (b*t)]
  · intro he
    have hz : s = 0 := by
      rcases hs with h|h
      · exact h
      · rw [eq_neg_of_add_eq_zero_left he,abs_neg] at h
        exact (h₂.ne h).elim
    rw [hz,zero_add] at he
    exact ⟨hz,(mul_eq_zero.mp he).resolve_left hb.ne'⟩

variable {u v : Block}

theorem separate (hx : x ∈ Set.Ioo (0 : ℝ) (4/5)) (hd : second x u ≠ second x v)
    (k : ℕ) (i j : PairWord (mlen k)) (h : reveal u v k i = reveal u v k j) :
    |second x i - second x j| ≤ 2 * |second x u - second x v| ∧
      (second x i = second x j → i = j) := by
  have hD : 0 < |second x u - second x v| := abs_pos.mpr (sub_ne_zero.mpr hd)
  have ht : 2*x^25 < 1 := by
    have he := pow_le_pow_left₀ hx.1.le hx.2.le 25
    linarith
  induction k with
  | zero =>
    rw [zero_unique i j,sub_self,abs_zero]
    exact ⟨by linarith,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨⟨a,c⟩,rfl⟩ := (catEquiv 25 (mlen k)).surjective i
    obtain ⟨⟨b,d⟩,rfl⟩ := (catEquiv 25 (mlen k)).surjective j
    simp only [cat_map,reveal_cat,List.cons.injEq] at h
    have hs : (second x a - second x b = 0 ∨
        |second x a - second x b| = |second x u - second x v|) ∧
        (second x a - second x b = 0 → a = b) := by
      rcases merge_cases h.1 with he|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [he,sub_self]
        exact ⟨Or.inl rfl,fun _ => rfl⟩
      · exact ⟨Or.inr rfl,fun hz => (hd (sub_eq_zero.mp hz)).elim⟩
      · exact ⟨Or.inr (abs_sub_comm ..),fun hz => (hd (sub_eq_zero.mp hz).symm).elim⟩
    obtain ⟨hc,he⟩ := ih _ _ h.2
    obtain ⟨hl,hi⟩ := two_place hs.1 hD (pow_pos hx.1 _) ht hc
    change |second x (cat a c) - second x (cat b d)| ≤ _ ∧
      (second x (cat a c) = second x (cat b d) → cat a c = cat b d)
    rw [second_cat,second_cat,← sub_eq_zero,add_sub_add_comm,← mul_sub]
    exact ⟨hl,fun hz => by rw [hs.2 (hi hz).1,he (sub_eq_zero.mp (hi hz).2)]⟩

end WordComponents
