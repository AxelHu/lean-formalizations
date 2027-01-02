import FWSorted

noncomputable section
open Finset
namespace FiniteWhitney

namespace DistanceTail

variable {d P : ℕ → ℝ} (h : DistanceTail d P)

include h in
theorem last_gap {n B : ℕ} (hb : B < n)
    {θ t : ℝ} (hc : 0 < θ) (hc' : θ ≤ 1) (ht : 0 < t)
    (hp : t^n ≤ P n) :
    ∃ j, B ≤ j ∧ j ≤ 2*n ∧ 0 < d (j+1) ∧ (θ^(2*n)*t)^n * P n ≤ P j ∧
        (j = B ∨ (d j < t ∧ d j ≤ θ*d (j+1))) := by
  classical
  let s := (Icc B (2*n)).filter fun i => i = B ∨ d i < θ^(2*n+1-i)*t
  have hB : B ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩, .inl rfl⟩
  let j := s.max' ⟨B,hB⟩
  obtain ⟨hj,hbad⟩ := mem_filter.mp (show j ∈ s from s.max'_mem _)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hj
  have hnext : θ^(2*n-j)*t ≤ d (j+1) := by
    rcases hr.eq_or_lt with he | he
    · rw [he, Nat.sub_self, pow_zero, one_mul]
      exact h.terminal ht.le (by omega) hp
    by_contra! hg
    have hmem : j+1 ∈ s := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
      rwa [show 2*n+1-(j+1) = 2*n-j by omega]
    exact Nat.not_succ_le_self j (show j+1 ≤ j from s.le_max' _ hmem)
  have hd : θ^(2*n)*t ≤ d (j+1) := le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le hc' (Nat.sub_le _ _)) ht.le)
    hnext
  have hgl : 0 < θ^(2*n)*t := by positivity
  have hg := hd.trans (h.small _)
  refine ⟨j,hl,hr,hgl.trans_le hd,h.retained hgl.le hg n hd,?_⟩
  rcases hbad with he | he
  · exact Or.inl he
  right
  refine ⟨he.trans_le (mul_le_of_le_one_left ht.le (pow_le_one₀ hc.le hc')),he.le.trans ?_⟩
  rw [show 2*n+1-j = (2*n-j)+1 by omega, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left hnext hc.le

end DistanceTail


/-- The scale used once the cost A and the geometric ratio θ are known. -/
def gapScale (n : ℕ) (θ δ A : ℝ) : ℝ := θ^(2*n) * δ / (2*A)

theorem scale_identity (n : ℕ) (θ δ A : ℝ) (hA : 0 < A) :
    let z := gapScale n θ δ A
    (θ^(2*n) * (z / (2*A)))^n * δ^n = z^(2*n) := by
  dsimp only [gapScale]
  rw [← mul_pow, pow_mul (θ^(2*n)*δ/(2*A)) 2 n]
  congr 1
  field_simp

/-- No asymptotic slack in the gap argument is needed. The number s
of roots does not appear in the final powers of the comparison. -/
theorem DistanceTail.uniform_price {d P : ℕ → ℝ} (h : DistanceTail d P)
    {n B L : ℕ} (hb : B < n)
    {θ δ A U : ℝ} (hc : 0 < θ) (hc' : θ ≤ 1) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hD : δ^n = P n) (ha : P B ≤ U)
    (hgap : ∀ j, B < j → j ≤ 2*n → 0 < d (j+1) →
      d j < 1/(2*A) → d j ≤ θ*d (j+1) →
      ∀ x : ℝ, 0 ≤ x → x^(2*n) ≤ P j → P j^L * x ≤ A*(U + d j * P j^L)) :
    (gapScale n θ δ A ^ (2*n))^(L+1) ≤ 2*A*U := by
  have hn : 0 < n := by omega
  have hA' : 0 < A := by linarith
  have hA₂ : 1 ≤ 2*A := by linarith
  have hδ' : δ ≤ 1 := by
    rw [← pow_le_pow_iff_left₀ hδ.le (by norm_num : (0:ℝ) ≤ 1) hn.ne', hD, one_pow]
    exact h.price_small n
  let z := gapScale n θ δ A
  let t := z / (2*A)
  have hz : 0 < z := by unfold z gapScale; positivity
  have ht : 0 < t := by unfold t; positivity
  have hzδ : z ≤ δ :=
    (div_le_self (by positivity) hA₂).trans
      (mul_le_of_le_one_left hδ.le (pow_le_one₀ hc.le hc'))
  have htδ : t ≤ δ := (div_le_self hz.le hA₂).trans hzδ
  have hz' := hzδ.trans hδ'
  have ht' : t^n ≤ P n := (pow_le_pow_left₀ ht.le htδ _).trans_eq hD
  obtain ⟨j,hl,hr,hp,hp',hg⟩ := h.last_gap hb hc hc' ht ht'
  have hprice : z^(2*n) ≤ P j := by
    rw [← hD] at hp'
    rwa [show (θ^(2*n)*t)^n * δ^n = z^(2*n) from scale_identity n θ δ A hA'] at hp'
  by_cases hB : j = B
  · have hlow : z^(2*n) ≤ U := hprice.trans (hB.symm ▸ ha)
    have h₁ : 0 ≤ U := (h.price_nonneg B).trans ha
    exact (pow_le_of_le_one (pow_nonneg hz.le _) (pow_le_one₀ hz.le hz')
      (Nat.succ_ne_zero L)).trans (hlow.trans (le_mul_of_one_le_left h₁ hA₂))
  obtain ⟨hd,hs⟩ := hg.resolve_left hB
  have ht'' : t ≤ 1 / (2*A) := div_le_div_of_nonneg_right hz' (by positivity)
  have hh := hgap j (lt_of_le_of_ne hl (Ne.symm hB)) hr hp (hd.trans_le ht'') hs z hz.le hprice
  have hcost : 2*A * d j ≤ z := by
    rw [← le_div_iff₀' (by positivity : 0 < 2*A)]
    exact hd.le
  have hcst := mul_le_mul_of_nonneg_right hcost (pow_nonneg (h.price_nonneg j) L)
  have he : P j^L * z ≤ 2*A*U := by linarith
  rw [pow_succ]
  refine le_trans ?_ he
  exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hz.le _) hprice _)
    (pow_le_of_le_one hz.le hz' (by omega)) (pow_nonneg hz.le _) (pow_nonneg (h.price_nonneg _) _)


end FiniteWhitney
