module
public import TriplePrice.OptimalBands

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

def smith (p e i : ℕ) := A p / (p:ℝ)^i + base p e i

theorem cap_strict (hp : 2 ≤ p) (hi : i < e) :
    cap p e (i+1) < cap p e i := by
  have h₀ := (levels_pos hp).1
  have ht := pow_pos (p_pos hp) i
  rw [cap,cap,ite_eq_left hi]
  split
  · apply div_lt_div_of_pos_left h₀ ht
    rw [pow_succ]
    exact lt_mul_of_one_lt_right ht (by linarith [p_real hp])
  exact div_pos h₀ ht

theorem start_eq (hp : 2 ≤ p) (hi : i+1 < e) :
    start p e i = smith p (e-1) i := by
  have h : ((e-(i+1) : ℕ):ℝ) = ((e-1-(i+1) : ℕ):ℝ) + 1 := by
    exact_mod_cast (show e-(i+1) = e-1-(i+1)+1 by omega)
  have h' : A p + 1 = A p * p := by linarith only [(levels_mul hp).1]
  have hu : A p / (p:ℝ)^i = (A p+1) / (p:ℝ)^(i+1) := by
    rw [h',pow_succ,mul_div_mul_right _ _ (p_pos hp).ne']
  rw [start,cap,ite_eq_left hi,smith,base,base,h,hu]
  ring

/-- The three branches are exactly the original table, including either
choice at a common endpoint. Index j here stands for digit j+1. -/
theorem table (hp : 2 ≤ p) (hi : i < e) (hl : cap p e (i+1) ≤ c) (hu : c ≤ cap p e i)
    (hj : j < e) :
    weight p e j c = if j < i then smith p (e-1) j
      else if j = i then c + base p e j else smith p e j := by
  rcases lt_trichotomy j i with h|rfl|h
  · rw [ite_eq_left h,weight,fill_bot hp (hu.trans (cap_anti hp e h)),add_zero]
    exact start_eq hp (by omega)
  · simp only [lt_self_iff_false,ite_false,ite_true,weight_middle hl hu,add_comm]
  rw [ite_eq_right h.not_gt,ite_eq_right h.ne',weight,fill_top hp ((cap_anti hp e h).trans hl),
    start,smith,show cap p e j = A p / (p:ℝ)^j by simp [cap,hj]]
  ring

theorem interval (hp : 2 ≤ p) (he : 0 < e) (hc : 0 < c) (hc' : c < A p)
    (ht : amount p e t = c) :
    ∃ i < e, cap p e (i+1) < c ∧ c ≤ cap p e i ∧
      base p e i + c ≤ t ∧
      (c < cap p e i → t ≤ base p e i + c) ∧
      (c = cap p e i → 0 < i ∧ t ≤ start p e (i-1)) := by
  obtain ⟨i,hi,hl,hu⟩ := lower_index he hc hc'.le
  have hv := upper_clip hp he i t
  rw [ht] at hv
  refine ⟨i,hi,hl,hu,?_,?_,?_⟩
  · linarith only [(le_max_iff.mp hv).resolve_left (not_le.mpr hl)]
  · intro hh
    have hw := lower_clip hp he i t
    rw [ht] at hw
    linarith only [(min_le_iff.mp hw).resolve_left (not_le.mpr hh)]
  intro hh
  have h₁ : 0 < i := Nat.pos_of_ne_zero (fun h => hc'.ne (hh.trans (h ▸ cap_zero p he)))
  have h₂ := cap_strict hp (show i-1 < e by omega)
  rw [Nat.sub_add_cancel h₁,← hh] at h₂
  have hw := lower_clip hp he (i-1) t
  rw [ht] at hw
  refine ⟨h₁,?_⟩
  rw [start,Nat.sub_add_cancel h₁,← hh]
  linarith only [(min_le_iff.mp hw).resolve_left (not_le.mpr h₂)]

end TriplePrice.Charged.Bands
