module
public import WeightBlocks.PrefixGain

/-!
# A linear price for each height
Pair the first half of the phases with shifted phases. Shifts may depend on
the height being charged. No limit or equidistribution estimate is needed.
-/

@[expose] public section
namespace WeightBlocks
noncomputable section

def mid (J t : ℕ) : ℝ := 3/4 + (2*(t:ℝ)+1)/(4*J)

theorem mid_bounds {J t : ℕ} (ht : t < J) :
    3/4 ≤ mid J t ∧ mid J t ≤ 5/4 := by
  have h : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  unfold mid
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hh : (t:ℝ) + 1 ≤ J := by exact_mod_cast ht
    have hb : (2*(t:ℝ)+1)/(4*J) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*J)]
      linarith
    linarith

theorem gap_pair {x y : ℝ} (ha : 1/16 ≤ y-x) (hb : y-x ≤ 1/4) :
    1/16 ≤ gap x + gap y := by
  unfold gap
  rcases le_or_gt (round y) (round x) with h|h
  · have hc : (round y : ℝ) ≤ round x := by exact_mod_cast h
    linarith only [ha, hc, neg_le_abs (x-round x), le_abs_self (y-round y)]
  · have hc : (round x : ℝ) + 1 ≤ round y := by
      exact_mod_cast (show round x + 1 ≤ round y by omega)
    linarith only [hb, hc, le_abs_self (x-round x), neg_le_abs (y-round y)]

theorem subrange_le {m n d : ℕ} (f : ℕ → ℝ) (hd : d+m ≤ n)
    (hf : ∀ t, 0 ≤ f t) :
    ∑ t ∈ Finset.range m, f (d+t) ≤ ∑ t ∈ Finset.range n, f t := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hd) (fun t _ _ => hf t)
  rw [Finset.sum_range_add] at h
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun t _ => hf t)).trans h

theorem height_payment {M i : ℕ} {x : ℝ}
    (hm : 0 < M) (hd : 3^i ∣ M)
    (hx : 1/4 ≤ x) (hy : x ≤ 1) :
    ((2*M:ℕ):ℝ)/64 ≤ ∑ t ∈ Finset.range (2*M), gap (3^i * (x * mid (2*M) t)) := by
  obtain ⟨d,hd'⟩ := hd
  have hd₁ : d ≤ M := by
    rw [hd']
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have he : (M:ℝ) = 3^i*d := by exact_mod_cast hd'
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  let f := fun t => gap (3^i * (x * mid (2*M) t))
  have hz (t : ℕ) : 0 ≤ f t := abs_nonneg _
  have hpair (t : ℕ) : 1/16 ≤ f t + f (d+t) := by
    have diff : 3^i * (x * mid (2*M) (d+t)) - 3^i * (x * mid (2*M) t) = x/4 := by
      unfold mid
      push_cast
      field_simp
      rw [he]
      ring
    apply gap_pair <;> linarith
  have hh := Finset.sum_le_sum (s := Finset.range M) (fun t _ => hpair t)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hh
  have h₁ := subrange_le (d := 0) (m := M) (n := 2*M) f (by omega) hz
  simp only [zero_add] at h₁
  have h₂ := subrange_le (d := d) (m := M) (n := 2*M) f (by omega) hz
  change ((2*M:ℕ):ℝ)/64 ≤ ∑ t ∈ Finset.range (2*M), f t
  push_cast
  linarith only [hh, h₁, h₂]

theorem charges_lower {M h : ℕ} {x : ℝ}
    (hm : 0 < M) (hmul : 3^h ∣ M)
    (hx : 1/4 ≤ x) (hy : x ≤ 1) :
    h * (((2*M:ℕ):ℝ)/64) ≤ ∑ t ∈ Finset.range (2*M), charge (x * mid (2*M) t) h := by
  simp only [charge]
  rw [Finset.sum_comm]
  have hp (i : ℕ) (hi : i ∈ Finset.range h) :=
    height_payment (i:=i) hm
      (dvd_trans (Nat.pow_dvd_pow 3 (Finset.mem_range.mp hi).le) hmul) hx hy
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum hp

end
end WeightBlocks
