module
public import TriplePrice.ShortWitness
public import TriplePrice.BinaryRatios

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

theorem unit_amount (p : ℕ) (ht : 0 ≤ t) (ht' : t ≤ A p) : amount p 1 t = t := by
  simp [amount,fill,base,cap,ht,ht']

theorem half_best (hp : 2 ≤ p) (he : 2 ≤ e) (hβ : 0 < β) (ha : 0 < a) :
    Best p e 1 β a a (B p/2) ↔ amount p e (A p-B p/2) = B p/2 := by
  have he₀ : 0 < e := by omega
  have ht := (levels_pos hp).2.1
  have h₀ : 0 < A p-B p/2 := by
    linarith [(levels_mul hp).2.1,mul_le_mul_of_nonneg_left (p_real hp) ht.le]
  have h₁ : A p-B p/2 < A p := by linarith
  rw [best_iff hp he₀ (by decide) ha ha hβ]
  constructor
  · rintro ⟨t,h⟩
    rw [← unit_rate hp h₀ h₁ h.right]
    exact h.left
  have heq := mul_div_cancel₀ (A p-B p/2) ha.ne'
  intro h
  exact ⟨_,div_pos h₀ ha,by rw [heq,h],by rw [heq,unit_amount p h₀.le h₁.le]⟩

theorem half_boundary (hp : 2 ≤ p) (hβ : 0 < β) (ha : 0 < a) :
    Best p (p+2) 1 β a a (B p/2) := by
  have he : 2 ≤ p+2 := by omega
  have h : 0 < p+2 := by omega
  rw [half_best hp he hβ ha]
  obtain ⟨hl,hu⟩ := second_band hp he le_rfl
    (show B p/2 ≤ B p by linarith [(levels_pos hp).2.1])
  have hb : A p-B p/2-base p (p+2) 1 = B p/2 := by
    have hs := ((sign_cost hp (p+2)).2.1.mpr rfl)
    have hc := pivot_cost p (p+2)
    unfold activeTwo at hc
    have hbase : base p (p+2) 1 = (((p+2:ℕ):ℝ)-2)/p^2 := by
      change (((p+2)-2:ℕ):ℝ)/p^2 = _
      rw [Nat.cast_sub he,Nat.cast_ofNat]
    linarith only [hs,hc,hbase]
  have h₁ := lower_clip hp h 1 (A p-B p/2)
  have h₂ := upper_clip hp h 1 (A p-B p/2)
  rw [hb,min_eq_right hu] at h₁
  rw [hb,max_eq_right hl] at h₂
  exact h₂.antisymm h₁

theorem before_boundary (hp : 2 ≤ p) (he : 2 ≤ e) (hβ : 0 < β) (ha : 0 < a)
    (h : Best p e 1 β a a (B p/2)) : p+2 ≤ e := by
  by_contra! hs
  obtain ⟨d,_,_,h₁,h₂,h₃⟩ := short_witness hp he hs hβ ha
  exact (h.2.2 d h₁.le h₂.le).not_gt h₃

theorem odd_half_iff (hp : 3 ≤ p) (he : 2 ≤ e) (hβ : 0 < β) (ha : 0 < a) :
    Best p e 1 β a a (B p/2) ↔ e=p+2 := by
  have hp' : 2 ≤ p := by omega
  constructor
  · intro h
    have hh := before_boundary hp' he hβ ha h
    have h₀ : 0 < e := by omega
    exact ((crossed hp' h₀ h₀ ha ha hβ h h).pivot hp hh hh rfl rfl).2.1
  rintro rfl
  exact half_boundary hp' hβ ha

end TriplePrice.Charged.Bands
