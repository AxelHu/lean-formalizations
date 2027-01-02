module
public import TriplePrice.BandLevel

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

theorem amount_pos (hp : 2 ≤ p) (he : 0 < e) (ht : 0 < t) : 0 < amount p e t := by
  have hl := lower_clip hp he (e-1) t
  have h₁ : e-1 < e := by omega
  have h₂ : 0 < cap p e (e-1) := by
    rw [cap,ite_eq_left h₁]
    exact div_pos (levels_pos hp).1 (pow_pos (p_pos hp) _)
  have hz : base p e (e-1) = 0 := by simp [base,Nat.sub_add_cancel he]
  rw [hz,sub_zero] at hl
  exact (lt_min h₂ ht).trans_le hl

structure Shared (p e f : ℕ) (a b c t : ℝ) : Prop where
  pos : 0 < t
  left : amount p e (a*t) = c
  right : amount p f (b*t) = A p-c

theorem rate_exists (hp : 2 ≤ p) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (f : ℕ) :
    ∃ c t : ℝ, Shared p e f a b c t := by
  let T := (A p + base p e 0) / a
  let g (x : ℝ) := amount p e (a*x) + amount p f (b*x)
  have h₀ : g 0 ≤ A p := by
    unfold g
    rw [mul_zero,mul_zero,amount_zero hp e le_rfl,amount_zero hp f le_rfl,zero_add]
    exact (levels_pos hp).1.le
  have h₁ : A p ≤ g T := by
    have hu : a*T = A p + base p e 0 := mul_div_cancel₀ _ ha.ne'
    unfold g
    rw [amount_full hp he hu.ge]
    exact le_add_of_nonneg_right (amount_nonneg hp ..)
  have hc : Continuous g := ((amount_continuous p e).comp
      (continuous_const.mul continuous_id)).add
    ((amount_continuous p f).comp (continuous_const.mul continuous_id))
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 T hc (show A p ∈ Set.Icc (g 0) (g T) from ⟨h₀,h₁⟩)
  unfold g at ht
  refine ⟨_,t,?_,rfl,by linarith⟩
  by_contra! h
  rw [amount_zero hp e (mul_nonpos_of_nonneg_of_nonpos ha.le h),
    amount_zero hp f (mul_nonpos_of_nonneg_of_nonpos hb.le h)] at ht
  linarith [(levels_pos hp).1]

theorem Shared.interior (h : Shared p e f a b c t) (hp : 2 ≤ p)
    (he : 0 < e) (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) : 0 < c ∧ c < A p :=
  ⟨(amount_pos hp he (mul_pos ha h.pos)).trans_eq h.left,
    sub_pos.mp ((amount_pos hp hf (mul_pos hb h.pos)).trans_eq h.right)⟩

theorem lower_index (he : 0 < e) (hc : 0 < c) (hc' : c ≤ A p) :
    ∃ i < e, cap p e (i+1) < c ∧ c ≤ cap p e i := by
  let s := (range e).filter fun i => c ≤ cap p e i
  have hs : s.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr he,hc'.trans (cap_zero p he).ge⟩⟩
  let i := s.max' hs
  obtain ⟨hi,hc₁⟩ := mem_filter.mp (max'_mem s hs)
  refine ⟨i,mem_range.mp hi,?_,hc₁⟩
  by_contra! hn
  have h : i+1 < e := by
    by_contra h'
    simp [cap,h'] at hn
    linarith
  have hg : i+1 ≤ i := le_max' s _ (mem_filter.mpr ⟨mem_range.mpr h,hn⟩)
  omega

theorem left_active (hp : 2 ≤ p) (he : 0 < e) (hc : 0 < c) (hc' : c ≤ A p)
    (ht : amount p e t = c) : ∃ x, Active p e c x ∧ x ≤ t := by
  obtain ⟨i,hi,hl,hu⟩ := lower_index he hc hc'
  have hv := upper_clip hp he i t
  rw [ht] at hv
  have h := (le_max_iff.mp hv).resolve_left (not_le.mpr hl)
  refine ⟨c+base p e i,⟨i+1,by omega,hi,?_,?_⟩,by linarith⟩
  · rw [cap,ite_eq_left hi] at hu
    exact (le_div_iff₀ (pow_pos (p_pos hp) _)).mp hu
  rw [base,Nat.cast_sub (show i+1 ≤ e by omega)]

theorem unit_rate (hp : 2 ≤ p) (hc : 0 < c) (hc' : c < A p)
    (ht : amount p 1 t = c) : t = c := by
  have hl := lower_clip hp (by decide : 0 < 1) 0 t
  have hu := upper_clip hp (by decide : 0 < 1) 0 t
  simp only [ht,cap_zero p (show 0 < 1 by decide),show base p 1 0=0 by simp [base],
    show cap p 1 (0+1)=0 by simp [cap],sub_zero] at hl hu
  exact ((min_le_iff.mp hl).resolve_left (not_le.mpr hc')).antisymm
    ((le_max_iff.mp hu).resolve_left (not_le.mpr hc))

theorem Shared.long_side (h : Shared p e 1 a b c t) (hp : 2 ≤ p)
    (he : 0 < e) (ha : 0 < a) (hb : 0 < b) :
    ∃ x, Active p e c x ∧ x*b ≤ (A p-c)*a := by
  obtain ⟨h₁,h₂⟩ := h.interior hp he (by decide) ha hb
  obtain ⟨x,hx,ht⟩ := left_active hp he h₁ h₂.le h.left
  have hu := unit_rate hp (sub_pos.mpr h₂) (sub_lt_self _ h₁) h.right
  exact ⟨x,hx,by rw [← hu]; linarith only [mul_le_mul_of_nonneg_right ht hb.le]⟩

end TriplePrice.Charged.Bands
