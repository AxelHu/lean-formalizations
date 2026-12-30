import FiniteRows

/-! ### ClippedEntropy -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [Fintype ι]

lemma sum_square_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∑ i, p i ^ 2 ≤ 1 := by
  apply le_trans _ hs.le
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have he : p i ≤ 1 := (Finset.single_le_sum (f := p) (fun j _ ↦ hp j)
    (Finset.mem_univ i)).trans hs.le
  nlinarith only [mul_le_mul_of_nonneg_left he (hp i)]

lemma subprob (P : Price) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {s : ℝ}
    (he : ∑ i, p i = s) (hle : s ≤ 1) :
    s * P.A - P.B * (1-s) ≤ (∑ i, negMulLog (p i)) + P.B * ∑ i, p i ^ 2 := by
  have hs : 0 ≤ s := he ▸ Finset.sum_nonneg fun i _ ↦ hp i
  have hb := P.nonneg
  rcases hs.eq_or_lt with h|h
  · have ht (i : ι) : p i = 0 := le_antisymm
      ((Finset.single_le_sum (f := p) (fun j _ ↦ hp j) (Finset.mem_univ i)).trans (he.trans h.symm).le)
      (hp i)
    simp [ht, ← h,hb]
  let q := fun i ↦ p i / s
  have hq (i) : 0 ≤ q i := div_nonneg (hp i) hs
  have ho : ∑ i, q i = 1 := by
    unfold q
    simp only [div_eq_mul_inv, ← Finset.sum_mul, he, mul_inv_cancel₀ h.ne']
  have hd (i : ι) : p i = s * q i := (mul_div_cancel₀ _ h.ne').symm
  have hu : (∑ i, negMulLog (p i)) = negMulLog s + s * ∑ i, negMulLog (q i) := by
    simp only [hd,negMulLog_mul,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,ho,one_mul]
  have hv : (∑ i, p i ^ 2) = s ^ 2 * ∑ i, q i^2 := by
    simp only [hd,mul_pow,← Finset.mul_sum]
  have hw : s * (∑ i, q i^2) ≤ 1 :=
    mul_le_one₀ hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg (q i)) (sum_square_le hq ho)
  have hx := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hle)) (sub_nonneg.mpr hw)
  rw [hu,hv]
  nlinarith only [hx,mul_le_mul_of_nonneg_left (entropy_collision P hq ho) hs,
    negMulLog_nonneg hs hle]


def codeLen (K w : ℝ) := min K (-log w)

lemma code_cap (K w : ℝ) : codeLen K w ≤ K := min_le_left _ _

lemma kraft_point {w : ℝ} (hw : 0 ≤ w) (K : ℝ) :
    w * exp (codeLen K w) ≤ 1 := by
  rcases hw.eq_or_lt with rfl|hp
  · simp
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (min_le_right K (-log w))) hp.le).trans
  rw [exp_neg, exp_log hp, mul_inv_cancel₀ hp.ne']



lemma clipped (P : Price) {K : ℝ} (hK : P.A + P.B ≤ K)
    (w : ι → ℝ) (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    P.A ≤ (∑ i, w i * codeLen K (w i)) + P.B * ∑ i, w i ^ 2 := by
  let p := fun i ↦ if -log (w i) ≤ K then w i else 0
  let s := ∑ i, p i
  have h₁ (i) : 0 ≤ p i := by unfold p; split <;> simp [hp]
  have h₂ (i) : p i ≤ w i := by unfold p; split <;> simp [hp]
  have h₃ : s ≤ 1 := (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h₂ i)).trans hs.le
  have h₄ (i) : w i * codeLen K (w i) = negMulLog (p i) + K * (w i - p i) := by
    unfold codeLen p
    split
    next he =>
      rw [min_eq_right he, negMulLog]
      ring
    next he =>
      rw [min_eq_left (le_of_not_ge he),negMulLog_zero]
      ring
  have h₅ := Finset.sum_le_sum (s := Finset.univ)
    fun i _ ↦ pow_le_pow_left₀ (h₁ i) (h₂ i) 2
  have h₆ : (∑ i, w i * codeLen K (w i)) = (∑ i, negMulLog (p i)) + K * (1-s) := by
    simp only [h₄, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, s]
  rw [h₆]
  linarith only [subprob P p h₁ (s := s) rfl h₃, mul_le_mul_of_nonneg_left h₅ P.nonneg,
    mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr h₃)]

end FlagRecovery.Polygon
end

/-! ### RowTangent -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

def offer (K w r : ℝ) : ℝ := w * (negMulLog r + r * (1 + codeLen K w))

lemma tangent {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) (K t : ℝ) :
    offer K w r ≤ exp (-t) * (w * exp (codeLen K w)) + t * (w*r) := by
  have h := mul_le_mul_of_nonneg_left (log_tangent (exp_pos (t - codeLen K w)) hr) hw
  rw [one_div, ← exp_neg, log_exp, neg_sub, sub_eq_add_neg, exp_add] at h
  unfold offer
  linarith only [h]

variable {ι : Type*} [Fintype ι]

lemma kraft (K : ℝ) (w : ι → ℝ) (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i * exp (codeLen K (w i))) ≤ 1 + exp K * (1 - ∑ i, w i^2) := by
  have hi (i) : w i ≤ 1 :=
    (Finset.single_le_sum (f := w) (fun j _ ↦ hp j) (Finset.mem_univ i)).trans hs.le
  have h (i) : w i * exp (codeLen K (w i)) ≤ w i + exp K * (w i - w i^2) := by
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (code_cap K (w i))) (hp i)
    nlinarith only [mul_le_mul_of_nonneg_left (kraft_point (hp i) K) (hp i),
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (hi i))]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rwa [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib, hs] at hh

lemma sum_offer (K t : ℝ) (w r : ι → ℝ) (hp : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hr : ∀ i, 0 ≤ r i) :
    ∑ i, offer K (w i) (r i) ≤ exp (K-t) + t * ∑ i, w i * r i := by
  have h (i : ι) : offer K (w i) (r i) ≤ exp (K-t) * w i + t * (w i*r i) := by
    refine (tangent (hp i) (hr i) K t).trans (add_le_add_left ?_ _)
    rw [show exp (K-t) * w i = exp (-t) * (w i * exp K) by
      rw [sub_eq_add_neg,exp_add]; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (code_cap K (w i))) (hp i)) (exp_pos _).le
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,mul_one] at hh

end FlagRecovery.Polygon
end

/-! ### RowPivots -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def across (z : ι → ℝ) := ∑ i, ∑ j, off z i j

lemma column_bound (z : ι → ℝ) (i : ι) :
    (∑ j, off z i j) = z i * ∑ j, z j - z i ^ 2 := by
  have e (j) : off z i j = z i * z j - (if i=j then z i ^ 2 else 0) := by
    by_cases h : i = j <;> simp [h,off,sq]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma across_nonneg (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) : 0 ≤ across z := by
  have h (i j) : 0 ≤ off z i j := by
    unfold off
    split
    · exact le_rfl
    exact mul_nonneg (hz i) (hz j)
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h i j

lemma pivot_small (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (j : ι)
    (hm : ∀ i, z i ≤ z j) :
    (∑ i, z i) * ((∑ i, z i) - z j) ≤ across z := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [column_bound, mul_sub]
  exact sub_le_sub_left (by rw [sq]; exact mul_le_mul_of_nonneg_left (hm i) (hz i)) _

lemma pivot_large (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (j : ι) :
    z j * ((∑ i, z i) - z j) ≤ across z := by
  have h (i k) : 0 ≤ off z i k := by
    unfold off
    split
    · exact le_rfl
    exact mul_nonneg (hz i) (hz k)
  have he : (∑ k, off z j k) ≤ across z := Finset.single_le_sum
    (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ h i k) (Finset.mem_univ j)
  rw [mul_sub,← sq,← column_bound]
  exact he

end FlagRecovery.Polygon
end

/-! ### RowMajor -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma major_offer {K t : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t)
    (w r : ι → ℝ) (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hr : ∀ i, 0 ≤ r i)
    (j : ι) :
    (∑ i, offer K (w i) (r i)) ≤ 1 + exp (-t) * (1 - ∑ i, w i^2) +
      (K+t) * ((∑ i, w i * r i) - w j * r j) := by
  let u := fun i ↦ w i * exp (codeLen K (w i))
  let T := K + t
  let a := (1 - exp (-T)) * u j - T * (w j * r j)
  have h (i : ι) : offer K (w i) (r i) ≤ exp (-T) * u i + T * (w i*r i) +
      (if i = j then a else 0) := by
    by_cases he : i = j
    · subst i
      rw [if_pos rfl]
      unfold a u
      have hx := tangent (hp j) (hr j) K 0
      rw [neg_zero, exp_zero] at hx
      linarith only [hx]
    rw [if_neg he, add_zero]
    exact tangent (hp i) (hr i) _ _
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ j)] at hh
  have h₁ : exp (-T) ≤ 1 := exp_le_one_iff.mpr (by unfold T; linarith)
  have h₂ : u j ≤ 1 := kraft_point (hp j) K
  have h₃ : ∑ i, u i ≤ 1 + exp K * (1 - ∑ i, w i^2) := kraft K w hp hs
  have h₄ := mul_le_mul_of_nonneg_left h₃ (exp_pos (-T)).le
  rw [mul_add, ← mul_assoc, ← exp_add, show -T + K = -t by unfold T; ring] at h₄
  unfold a at hh
  change _ ≤ _ + T * _
  linarith only [hh,h₄,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]

end FlagRecovery.Polygon
end

/-! ### RowPenalty -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma tilted_row {K t : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t)
    (w r : ι → ℝ) (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, offer K (w i) (r i)) ≤ 1 + exp (-t) * (1 - ∑ i, w i^2) +
      4 * (K+1) * (K+t) * across (fun i ↦ w i * r i) := by
  let z := fun i ↦ w i * r i
  let a := ∑ i, z i
  let D := K+1
  let T := K+t
  have hz (i) : 0 ≤ z i := mul_nonneg (hp i) (hr i)
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hz i
  have hD : 0 ≤ D := by unfold D; linarith
  have hT : D ≤ T := by unfold D T; linarith
  have ht' : 0 ≤ T := hD.trans hT
  have hn : (Finset.univ : Finset ι).Nonempty := by
    by_contra! he
    simp [he] at hs
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ z hn
  have hm (i) := hj i (Finset.mem_univ i)
  by_cases h : 1 ≤ 4 * D * z j
  · apply (major_offer hK ht w r hp hs hr j).trans
    apply add_le_add_right
    have hx : z j ≤ a := Finset.single_le_sum (f := z) (fun i _ ↦ hz i) (Finset.mem_univ j)
    change T * (a-z j) ≤ 4 * D * T * across z
    have he := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)
    have hb := mul_le_mul_of_nonneg_left (pivot_large z hz j) (show 0 ≤ 4 * D by positivity)
    linarith only [mul_le_mul_of_nonneg_left he ht',mul_le_mul_of_nonneg_left hb ht']
  have h₁ : exp (K-D) ≤ 1/2 := by
    rw [show K-D = -1 by unfold D; ring,exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have h₂ : 0 ≤ exp (-t) * (1 - ∑ i, w i^2) :=
    mul_nonneg (exp_pos _).le (sub_nonneg.mpr (sum_square_le hp hs))
  apply (sum_offer K D w r hp hs hr).trans
  change exp (K-D) + D * a ≤ _ + 4 * D * T * across z
  by_cases he : 2*D*a ≤ 1
  · have hb := mul_nonneg (show 0 ≤ 4*D*T by positivity) (across_nonneg z hz)
    linarith only [h₁,h₂,he,hb]
  have hx : 1 ≤ 4 * D * (a-z j) := by linarith only [h,he]
  have hy := mul_le_mul_of_nonneg_left hx ha
  have hb := mul_le_mul_of_nonneg_left (pivot_small z hz j hm) (show 0 ≤ 4 * D by positivity)
  have hc : a ≤ 4 * D * across z := by linarith only [hy,hb]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hc ht',mul_le_mul_of_nonneg_right hT ha]

end FlagRecovery.Polygon
end

/-! ### TiltedPlane -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

/-- Clipping yields a finite-error supporting plane whose coefficient
does not deteriorate as the empirical list grows. -/
def tilted (P : Price) {K t : ℝ} (hK : 0 ≤ K) (hk : P.A + P.B ≤ K)
    (hB : 1 ≤ P.B) (ht : 1 ≤ t) : Plane where
  A := P.A - exp (-t)
  B := P.B - exp (-t)
  L := fun _ ↦ 4 * (K+1) * (K+t)
  nonneg := sub_nonneg.mpr ((exp_le_one_iff.mpr (by linarith only [ht])).trans hB)
  slope_nonneg := by
    intro x
    have : 0 ≤ t := by linarith
    positivity
  row := by
    intro ι _ _ N hN _ w hp hs
    refine ⟨fun i ↦ 1 + codeLen K (w i),fun r hr ↦ ?_⟩
    have hx : (∑ i, w i * (1 + codeLen K (w i))) =
        1 + ∑ i, w i * codeLen K (w i) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib,hs]
    apply (tilted_row hK ht w r hp hs hr).trans
    rw [hx]
    unfold across
    linarith only [clipped P hk w hp hs, show 0 < 2/N by positivity]

lemma first_price : tariff 1 = 2 * log 2 := by norm_num [tariff]

lemma price_one : 1 ≤ 2 * log 2 ∧ 2 * log 2 ≤ 2 := by
  have h := tariff_bounds (k := 1) one_pos
  rw [first_price] at h
  norm_num at h
  exact ⟨h.1.le, by linarith only [h.2]⟩

def tilted_one {t : ℝ} (ht : 1 ≤ t) : Plane :=
  tilted (line 1 one_pos) (K := 4) (by norm_num)
    (by simp only [line,Nat.cast_one,log_one,zero_add,div_one,first_price]
        linarith only [price_one.2])
    (by simpa only [line,first_price] using price_one.1) ht

end FlagRecovery.Polygon
end
