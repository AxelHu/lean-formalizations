module
public import TriplePrice.BandTable

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

theorem second_band (hp : 2 ≤ p) (he : 2 ≤ e) (hc : B p / 2 ≤ c) (hc' : c ≤ B p) :
    cap p e (1+1) ≤ c ∧ c ≤ cap p e 1 := by
  have h₀ := (levels_pos hp).2.1
  have h₁ : cap p e 2 ≤ C p := by
    rw [cap]
    split
    · simp only [C,B,div_eq_mul_inv,mul_inv_rev,sq,mul_assoc,le_refl]
    exact (levels_pos hp).2.2.le
  have h₂ : C p ≤ B p / 2 := div_le_div_of_nonneg_left h₀.le (by norm_num) (p_real hp)
  exact ⟨h₁.trans (h₂.trans hc),by simpa [cap,show 1 < e by omega,B] using hc'⟩

theorem cost_move (hp : 2 ≤ p) (he : 2 ≤ e)
    (hc : B p / 2 ≤ c) (hc' : c ≤ B p) (F : ℝ → ℝ) (a : ℝ) :
    cost p e F a c - cost p e F a (B p/2) =
      a*F (activeTwo p e c / a) - a*F (activeTwo p e (B p/2) / a) := by
  obtain ⟨hl,hu⟩ := second_band hp he hc hc'
  obtain ⟨hl',hu'⟩ := second_band hp he le_rfl (hc.trans hc')
  rw [cost,cost,← sum_sub_distrib,sum_eq_single_of_mem 1 (mem_range.mpr he)]
  · rw [weight_middle hl hu,weight_middle hl' hu']
    have h : base p e 1 = ((e : ℝ)-2)/p^2 := by
      change ((e-2:ℕ):ℝ)/p^2 = _
      rw [Nat.cast_sub he,Nat.cast_ofNat]
    rw [h,add_comm _ c,add_comm _ (B p/2)]
    rfl
  intro j hj hn
  rw [table hp he hl hu (mem_range.mp hj),table hp he hl' hu' (mem_range.mp hj)]
  simp only [ite_eq_right hn,sub_self]

theorem cost_one (p : ℕ) (hc : 0 ≤ c) (hc' : c ≤ A p) (F : ℝ → ℝ) (a : ℝ) :
    cost p 1 F a c = a * F (c/a) := by
  have he := weight_middle (i := 0) (e := 1) (show cap p 1 (0+1) ≤ c by simpa [cap] using hc)
    (show c ≤ cap p 1 0 by simpa [cap] using hc')
  simp [cost,he,base]

theorem short_witness (hp : 2 ≤ p) (he : 2 ≤ e) (hs : e < p+2) (hβ : 0 < β) (ha : 0 < a) :
    ∃ d, B p/2 < d ∧ d ≤ B p ∧ 0 < d ∧ d < A p ∧
      pair p e 1 (digitLog p β) a a d < pair p e 1 (digitLog p β) a a (B p/2) := by
  let x := activeTwo p e (B p/2)
  let y := A p-B p/2
  have hxy : x < y := sub_neg.mp ((pivot_cost p e).trans_lt ((sign_cost hp e).2.2.mpr hs))
  let u := min (B p/2) ((y-x)/2)
  have hB := (levels_pos hp).2.1
  have hBA : B p < A p := by
    have hw := (levels_mul hp).2.1
    linarith [mul_le_mul_of_nonneg_left (p_real hp) hB.le]
  have hu : 0 < u := lt_min (by linarith) (by linarith)
  have hd : B p/2 + u ≤ B p := by linarith [show u ≤ B p/2 from min_le_left ..]
  have hx : x+u < y := by linarith [show u ≤ (y-x)/2 from min_le_right ..]
  have h₁ := log_transfer (x := x/a) (y := y/a) hp hβ (div_pos hu ha)
    (by rw [← add_div];exact (div_lt_div_iff_of_pos_right ha).mpr hx)
  rw [← add_div,← sub_div] at h₁
  refine ⟨B p/2+u,lt_add_of_pos_right _ hu,hd,by linarith,hd.trans_lt hBA,?_⟩
  have hm := cost_move hp he (le_add_of_nonneg_right hu.le) hd (digitLog p β) a
  rw [show activeTwo p e (B p/2+u) = x+u by unfold x activeTwo;ring] at hm
  rw [show activeTwo p e (B p/2) = x from rfl] at hm
  rw [pair,pair,cost_one p (by linarith) (by linarith),cost_one p (by linarith) (by linarith),
    show A p-(B p/2+u) = y-u by unfold y;ring]
  unfold y at *
  linarith only [hm,mul_lt_mul_of_pos_left h₁ ha]

end TriplePrice.Charged.Bands
