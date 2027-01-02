import STInterval

/-! # One-stage and two-stage dimension lower bounds -/


noncomputable section
open Filter Set Topology
open scoped NNReal ENNReal

namespace Simultaneous


/-- Every length-4e interval contains a closed target interval of length l. -/
def mesh (S : Set ℝ) (e l : ℝ) :=
  ∀ a : ℝ, ∃ b : ℝ, a ≤ b ∧ b+l ≤ a+4*e ∧ Icc b (b+l) ⊆ S

namespace Tile

theorem linear_to_holder {r w s z u : ℝ} (hr : 0 < r) (hw : w ≤ r ^ s)
    (hs : 0 < s) (hs' : s ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ r)
    (hu : u * r ≤ 8 * w * z) : u ≤ 8 * z ^ s := by
  rcases hz.eq_or_lt with h | h
  · subst z
    rw [Real.zero_rpow hs.ne', mul_zero]
    exact nonpos_of_mul_nonpos_left (by simpa using hu) hr
  have hpow := Real.rpow_le_rpow_of_exponent_ge (div_pos h hr)
    ((div_le_one hr).mpr hz') hs'
  rw [Real.rpow_one, Real.div_rpow hz hr.le] at hpow
  have hzpow := (div_le_div_iff₀ hr (Real.rpow_pos_of_pos hr s)).mp hpow
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ 8 * w * z := hu
    _ ≤ 8 * r ^ s * z := by gcongr
    _ ≤ _ := by linarith

theorem gap {a b e w r s d t u x y : ℝ} (hr : 0 < r) (he : 0 < e)
    (hw : 0 < w) (heq : d * r = 16 * e * w)
    (hg : w ≤ r ^ s) (hs : 0 < s) (hs' : s ≤ 1)
    {i j : ℤ} (hij : i < j)
    (ht : t ∈ Icc (a+i*d) (a+i*d+d))
    (hu : u ∈ Icc (a+j*d) (a+j*d+d))
    (hx : x ∈ Icc (b+8*e*i) (b+8*e*i+4*e))
    (hy : y ∈ Icc (b+8*e*j) (b+8*e*j+4*e))
    (hx' : b ≤ x) (hy' : y ≤ b+r) :
    |t-u| ≤ 8 * |x-y| ^ s := by
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
  have hd : 0 < d := pos_of_mul_pos_left (by rw [heq]; positivity) hr.le
  have ht' : t ≤ u := by nlinarith [ht.2, hu.1]
  have hyx : 4 * e * (j-i : ℝ) ≤ y - x := by nlinarith [hx.2, hy.1]
  have hxy : x ≤ y := by nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr ht'), abs_of_nonpos (sub_nonpos.mpr hxy),
    neg_sub, neg_sub]
  apply linear_to_holder hr hg hs hs' (sub_nonneg.mpr hxy) (by linarith)
  have htu : u - t ≤ 2 * (j-i : ℝ) * d := by nlinarith [ht.1, hu.2]
  calc
    _ ≤ 2 * (j-i : ℝ) * d * r := mul_le_mul_of_nonneg_right htu hr.le
    _ = 8 * w * (4 * e * (j-i : ℝ)) := by rw [mul_assoc, heq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hyx (by positivity)

end Tile

namespace Tile

/-- A split at one resolution. The output sizes are prescribed and uniform,
so a second split may be made within the same observation level. -/
theorem divide (P : Tile) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hP : P.good s)
    {S : Set ℝ} {e l d : ℝ} (hnet : mesh S e l)
    (he : 0 < e) (hl : 0 < l) (he' : 32 * e ≤ P.r)
    (hd : d = 16 * e * P.w / P.r) (hd' : d ≤ l ^ s) :
    ∃ N, P.splits s N ∧ ∀ t : ℝ, (N t).w = d ∧ (N t).r = l ∧ (N t).dst ⊆ S := by
  have hr := P.hr
  have hw := P.hw
  have hpos : 0 < d := by rw [hd]; positivity
  have heq : d * P.r = 16 * e * P.w := (eq_div_iff hr.ne').mp hd
  have hdw : d ≤ P.w / 2 := by
    apply le_of_mul_le_mul_right _ hr
    rw [heq]
    nlinarith
  let base (i : ℤ) := P.b + 8 * e * i
  choose out hout using fun i : ℤ => hnet (base i)
  let child (i : ℤ) : Tile := ⟨P.a + i*d, d, out i, l, hpos, hl⟩
  let index (t : ℝ) : ℤ := ⌊(t-P.a)/d⌋
  let N (t : ℝ) := child (index t)
  have hmem (t : ℝ) : t ∈ (N t).src := by
    have h₁ := (le_div_iff₀ hpos).mp (Int.floor_le ((t-P.a)/d))
    have h₂ := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one ((t-P.a)/d))
    change P.a + (index t : ℝ) * d ≤ t ∧ t ≤ P.a + (index t : ℝ)*d+d
    unfold index
    constructor <;> linarith
  have hb {t x : ℝ} (hx : x ∈ (N t).dst) :
      x ∈ Icc (P.b+8*e*(index t : ℝ)) (P.b+8*e*(index t : ℝ)+4*e) := by
    exact ⟨(hout (index t)).1.trans hx.1, hx.2.trans (hout (index t)).2.1⟩
  have hsub (t : ℝ) (ht : t ∈ P.src) : (N t).dst ⊆ P.dst := by
    intro x hx
    have hlo := (hmem t).1
    change P.a + (index t : ℝ) * d ≤ t at hlo
    have hi : 0 ≤ (index t : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr ht.1) hpos.le)
    have hi' : (index t : ℝ) * d ≤ P.w := by linarith [ht.2]
    have hshift : 8 * e * (index t : ℝ) ≤ P.r / 2 := by
      apply le_of_mul_le_mul_right _ hw
      have hm := mul_le_mul_of_nonneg_right hi' hr.le
      rw [mul_assoc, heq] at hm
      linarith
    exact ⟨by linarith [(hb hx).1, mul_nonneg he.le hi],
      by linarith [(hb hx).2]⟩
  refine ⟨N, ⟨fun t ht => ⟨hmem t, hsub t ht, hdw, hd'⟩, ?_⟩,
    fun t => ⟨rfl, rfl, (hout (index t)).2.2⟩⟩
  intro t ht u hu
  rcases lt_trichotomy (index t) (index u) with h | h | h
  · right
    intro x hx y hy
    exact gap (a := P.a) hr he hw heq hP hs hs' h (hmem t) (hmem u) (hb hx) (hb hy)
      (hsub t ht hx).1 (hsub u hu hy).2
  · left
    exact congrArg child h
  · right
    intro x hx y hy
    rw [abs_sub_comm t u, abs_sub_comm x y]
    exact gap (a := P.a) hr he hw heq hP hs hs' h (hmem u) (hmem t) (hb hy) (hb hx)
      (hsub u hu hy).1 (hsub t ht hx).2

end Tile

theorem eventually_absorb {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * u ^ n ≤ v ^ n := by
  have hv : 0 < v := hu.trans_lt huv
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hu hv.le)
    ((div_lt_one hv).mpr huv)
  have hm : Tendsto (fun n : ℕ => K * (u / v) ^ n) atTop (𝓝 0) := by
    simpa using h.const_mul K
  filter_upwards [hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change K * (u/v)^n < 1 at hn
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hv _)] at hn
  exact hn.le

theorem pow_then_rpow {v : ℝ} (hv : 0 < v) (n : ℕ) (s : ℝ) :
    (v ^ n) ^ s = (v ^ s) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, mul_comm,
    Real.rpow_mul hv.le, Real.rpow_natCast]

theorem via_one_mesh {T : ℕ → Set ℝ} {s C D u v : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hc : 0 < C) (hd : 0 < D)
    (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hsep : u < v ^ s)
    (hm : ∀ N : ℕ, ∃ n ≥ N, mesh (T n) (C * u ^ n) (D * v ^ n)) :
    ENNReal.ofReal s ≤ dimH (Icc (0 : ℝ) 1 ∩ infinitelyOften T) := by
  apply dimension_of_refinable hs
  intro P hP j
  have hr := P.hr
  have hw := P.hw
  have h1 := eventually_absorb hu.le hu' (32 * C / P.r)
  have h2 := eventually_absorb hu.le hsep (16 * C * P.w / P.r / D^s)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  obtain ⟨n, hn, mesh'⟩ := hm (max N j)
  obtain ⟨h₁, h₂⟩ := hN n (le_trans (le_max_left _ _) hn)
  have h₁' : 32 * (C * u^n) ≤ P.r := by
    rw [one_pow, div_mul_eq_mul_div, div_le_one hr] at h₁
    linarith
  have h₂' : 16 * (C * u^n) * P.w / P.r ≤ (D * v^n)^s := by
    rw [Real.mul_rpow hd.le (pow_pos hv _).le, pow_then_rpow hv]
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hd s)] at h₂
    convert h₂ using 1 <;> ring
  obtain ⟨f, hf, h⟩ := P.divide hs hs' hP mesh' (by positivity)
    (by positivity) h₁' rfl h₂'
  exact ⟨f, hf, fun t _ => ⟨n, le_trans (le_max_right _ _) hn, (h t).2.2⟩⟩

theorem via_two_meshes {S T : ℕ → Set ℝ} {s u v w z : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (hu' : u < 1) (hsep : u < v ^ s) (hw' : w < v)
    (hsep' : w * u / v < z ^ s)
    (hm : ∀ n : ℕ, mesh (S n) (u ^ n) (v ^ n))
    (hm' : ∀ n : ℕ, mesh (T n) (w ^ n) (z ^ n)) :
    ENNReal.ofReal s ≤
      dimH (Icc (0 : ℝ) 1 ∩ infinitelyOften (fun n => S n ∩ T n)) := by
  apply dimension_of_refinable hs
  intro P hP j
  have hr := P.hr
  have h0 := eventually_absorb hu.le hu' (32 / P.r)
  have h1 := eventually_absorb hu.le hsep (16 * P.w / P.r)
  have h2 := eventually_absorb hw.le hw' 32
  have h3 := eventually_absorb (by positivity) hsep' (256 * P.w / P.r)
  obtain ⟨n, hn, h₀, h₁, h₂, h₃⟩ :=
    ((eventually_ge_atTop j).and (h0.and (h1.and (h2.and h3)))).exists
  rw [one_pow, div_mul_eq_mul_div, div_le_one hr] at h₀
  let d := 16 * u^n * P.w / P.r
  have h₁' : d ≤ (v^n)^s := by
    rw [pow_then_rpow hv]
    unfold d
    convert h₁ using 1
    ring
  have h₃' : 16 * w^n * d / v^n ≤ (z^n)^s := by
    rw [pow_then_rpow hz]
    rw [div_pow, mul_pow] at h₃
    unfold d
    convert h₃ using 1
    ring
  obtain ⟨f, hf, hf'⟩ := P.divide hs hs' hP (hm n) (pow_pos hu n)
    (pow_pos hv n) h₀ rfl h₁'
  have obtain_second (Q : Tile) : ∃ g, Q.good s → Q.w = d → Q.r = v^n →
      Q.splits s g ∧ ∀ t : ℝ, (g t).dst ⊆ T n := by
    by_cases hQ : Q.good s ∧ Q.w = d ∧ Q.r = v^n
    · obtain ⟨g, hg, h⟩ := Q.divide hs hs' hQ.1 (hm' n) (pow_pos hw n)
        (pow_pos hz n) (by rw [hQ.2.2]; exact h₂)
        (by rw [hQ.2.1, hQ.2.2]) h₃'
      exact ⟨g, fun _ _ _ => ⟨hg, fun t => (h t).2.2⟩⟩
    · exact ⟨fun _ => Q, fun h i k => (hQ ⟨h, i, k⟩).elim⟩
  choose g hg using obtain_second
  have hfg (t : ℝ) (ht : t ∈ P.src) :=
    hg (f t) ((hf.1 t ht).2.2.2) (hf' t).1 (hf' t).2.1
  refine ⟨fun t => g (f t) t, Tile.compose hf (fun t ht => (hfg t ht).1), ?_⟩
  intro t ht
  have hsub := ((hfg t ht).1.1 t (hf.1 t ht).1).2.1
  exact ⟨n, hn, subset_inter (hsub.trans (hf' t).2.2) ((hfg t ht).2 t)⟩

end Simultaneous
