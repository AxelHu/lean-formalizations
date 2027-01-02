import WHPenalty

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

/-- The k-th root quotient tends to zero, stated with arbitrary
    exponential tolerances. -/
def Smaller (p q : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ k in atTop, p k ≤ b^k * q k

namespace Selection

theorem choose_index (A : ℕ → Weight) {p : ℕ → ℝ}
    (hp : ∀ l, Smaller p (A l).L) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ᶠ k in atTop, p k ≤ (1 / scale (r k))^k * (A (r k)).L k := by
  classical
  let ok (k l : ℕ) := p k ≤ (1 / scale l)^k * (A l).L k
  let I (k : ℕ) := insert 0 ((range (k+1)).filter (ok k))
  have hn (k : ℕ) : (I k).Nonempty := ⟨0, mem_insert_self _ _⟩
  let r (k : ℕ) := (I k).max' (hn k)
  have h (l : ℕ) : ∀ᶠ k in atTop, ok k l := hp l _ (one_div_pos.mpr (scale_pos _))
  refine ⟨r, tendsto_atTop.2 (fun l => ?_), ?_⟩
  · filter_upwards [h l,eventually_ge_atTop l] with k hkl hl
    exact le_max' (I k) l <| mem_insert_of_mem <| mem_filter.mpr
      ⟨mem_range.mpr (by omega),hkl⟩
  filter_upwards [h 0] with k hk
  have hr : r k ∈ I k := max'_mem _ _
  rcases mem_insert.mp hr with h'|h'
  · rw [h']
    exact hk
  exact (mem_filter.mp h').2

lemma geometric_absorb {P Q : ℕ → ℝ} {b H C : ℝ}
    (hH : 0 < H) (h : H < b) (hQ : ∀ k, 0 ≤ Q k)
    (hle : ∀ k : ℕ, P k ≤ C * H^k * Q k) :
    ∀ᶠ k in atTop, P k ≤ b^k * Q k := by
  have hb := hH.trans h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos hH hb).le ((div_lt_one hb).mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const one_pos] with k hk
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hb k)] at hk
  exact (hle k).trans (mul_le_mul_of_nonneg_right hk.le (hQ k))

end Selection

end MixedWhitney
