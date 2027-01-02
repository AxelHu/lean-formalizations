module
public import TriplePrice.SharedRate
public import TriplePrice.DigitTangent

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

theorem weight_clip (hp : 2 ≤ p) (e i : ℕ) (x : ℝ) :
    weight p e i x = max (start p e i)
      (min (base p e i + cap p e i) (base p e i + x)) := by
  have hl := cap_anti hp e (Nat.le_succ i)
  rw [min_add_add_left]
  rcases le_total x (cap p e (i+1)) with h|h
  · rw [weight,fill_bot hp h,add_zero,min_eq_right (h.trans hl)]
    exact (max_eq_left (add_le_add le_rfl h)).symm
  rw [weight,start,max_eq_right (add_le_add le_rfl (le_min hl h)),fill,min_eq_left h]
  ring

theorem common_clip (hp : 2 ≤ p) (he : 0 < e) (ht : amount p e t = c) (i : ℕ) :
    weight p e i c = max (start p e i) (min (base p e i + cap p e i) t) := by
  rw [← ht,weight,clipped hp he,← weight,weight_clip hp,add_sub_cancel]

theorem weight_bounds (hp : 2 ≤ p) (e i : ℕ) (x : ℝ) :
    start p e i ≤ weight p e i x ∧ weight p e i x ≤ base p e i + cap p e i := by
  refine ⟨le_add_of_nonneg_right (fill_nonneg hp e i x),?_⟩
  unfold weight start
  linarith only [fill_le hp e i x]

variable {F D : ℝ → ℝ}

theorem Supported.steep (s : Supported F D) (ha : 0 < a) (hn : x ≠ y)
    (hu : x < y → a*t ≤ x) (hl : y < x → x ≤ a*t) :
    D t * (y-x) < a*F (y/a) - a*F (x/a) := by
  have h : D t * (y-x) ≤ D (x/a) * (y-x) := by
    rcases hn.lt_or_gt with h|h
    · exact mul_le_mul_of_nonneg_right (s.increasing.monotone
        ((le_div_iff₀ ha).mpr (by rw [mul_comm];exact hu h))) (sub_nonneg.mpr h.le)
    exact mul_le_mul_of_nonpos_right (s.increasing.monotone
      ((div_le_iff₀ ha).mpr (by rw [mul_comm];exact hl h))) (sub_nonpos.mpr h.le)
  apply h.trans_lt
  have h₁ := s.lower (show x/a ≠ y/a from fun heq => hn ((div_left_inj₀ ha.ne').mp heq))
  rw [← sub_div,← mul_div_assoc,div_lt_iff₀ ha] at h₁
  linarith only [h₁]

theorem at_digit (hp : 2 ≤ p) (he : 0 < e) (ha : 0 < a)
    (ht : amount p e (a*t) = c) (s : Supported F D)
    (h : fill p e i c ≠ fill p e i d) :
    D t * (fill p e i d - fill p e i c) <
      a * F (weight p e i d/a) - a * F (weight p e i c/a) := by
  have hw := common_clip hp he ht i
  obtain ⟨hl,hu⟩ := weight_bounds hp e i d
  rw [show fill p e i d - fill p e i c = weight p e i d - weight p e i c by
    unfold weight; ring]
  apply s.steep ha (by simpa only [weight,ne_eq,add_right_inj] using h)
  · intro hlt
    rw [hw] at hlt ⊢
    obtain h₁ := lt_of_lt_of_le hlt hu
    have h₂ := (min_lt_iff.mp (max_lt_iff.mp h₁).2).resolve_left (lt_irrefl _)
    rw [min_eq_right h₂.le]
    exact le_max_right ..
  intro hlt
  rw [hw] at hlt ⊢
  have h₁ := lt_of_le_of_lt hl hlt
  have h₂ := (lt_max_iff.mp h₁).resolve_left (lt_irrefl _)
  rw [max_eq_right h₂.le]
  exact min_le_right ..

end TriplePrice.Charged.Bands
