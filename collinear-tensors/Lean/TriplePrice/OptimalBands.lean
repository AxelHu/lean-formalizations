module
public import TriplePrice.ClippedValue

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

def cost (p e : ℕ) (F : ℝ → ℝ) (a c : ℝ) :=
  ∑ i ∈ range e, a * F (weight p e i c / a)

def pair (p e f : ℕ) (F : ℝ → ℝ) (a b c : ℝ) :=
  cost p e F a c + cost p f F b (A p-c)

variable {F D : ℝ → ℝ}

theorem strict_cost (hp : 2 ≤ p) (he : 0 < e) (ha : 0 < a)
    (ht : amount p e (a*t) = c) (s : Supported F D)
    (hd : 0 ≤ d) (hd' : d ≤ A p) (h : c ≠ d) :
    D t * (d-c) < cost p e F a d - cost p e F a c := by
  have hc : 0 ≤ c := (amount_nonneg hp ..).trans ht.le
  have hc' : c ≤ A p := ht.ge.trans (amount_le hp he _)
  have heq (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ A p) :
      ∑ i ∈ range e, fill p e i x = x := (sum_fill p he h₀).trans (min_eq_right h₁)
  have hsum : (∑ i ∈ range e, D t * (fill p e i d - fill p e i c)) = D t * (d-c) := by
    rw [← mul_sum,sum_sub_distrib,heq d hd hd',heq c hc hc']
  rw [← hsum,cost,cost,← sum_sub_distrib]
  apply sum_lt_sum
  · intro i _
    by_cases hn : fill p e i c = fill p e i d
    · simp only [weight,hn,sub_self,mul_zero,le_refl]
    exact (at_digit hp he ha ht s hn).le
  have hx : ∃ i ∈ range e, fill p e i c ≠ fill p e i d := by
    by_contra! hn
    exact h ((heq c hc hc').symm.trans ((sum_congr rfl hn).trans (heq d hd hd')))
  obtain ⟨i,hi,hn⟩ := hx
  exact ⟨i,hi,at_digit hp he ha ht s hn⟩

theorem Shared.unique (h : Shared p e f a b c t)
    (hp : 2 ≤ p) (he : 0 < e) (hf : 0 < f) (ha : 0 < a) (hb : 0 < b)
    (s : Supported F D) (hd : 0 ≤ d) (hd' : d ≤ A p) (hne : c ≠ d) :
    pair p e f F a b c < pair p e f F a b d := by
  have h₁ := strict_cost hp he ha h.left s hd hd' hne
  have h₂ := strict_cost hp hf hb h.right s (sub_nonneg.mpr hd') (sub_le_self _ hd)
    (fun hh => hne (by linarith only [hh]))
  unfold pair
  linarith only [h₁,h₂]

/-- Both allocations and the common rate precede the objective. -/
theorem simultaneous (hp : 2 ≤ p) (he : 0 < e) (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) :
    ∃ c t, Shared p e f a b c t ∧ 0 < c ∧ c < A p ∧
      ∀ F D, Supported F D → ∀ d, 0 ≤ d → d ≤ A p → c ≠ d →
        pair p e f F a b c < pair p e f F a b d := by
  obtain ⟨c,t,ht⟩ := rate_exists hp he ha hb f
  obtain ⟨hc,hc'⟩ := ht.interior hp he hf ha hb
  exact ⟨c,t,ht,hc,hc',fun _ _ s _ => ht.unique hp he hf ha hb s⟩

def Best (p e f : ℕ) (β a b c : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ A p ∧ ∀ d, 0 ≤ d → d ≤ A p →
    pair p e f (digitLog p β) a b c ≤ pair p e f (digitLog p β) a b d

theorem best_iff (hp : 2 ≤ p) (he : 0 < e) (hf : 0 < f) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) : Best p e f β a b c ↔ ∃ t, Shared p e f a b c t := by
  constructor
  · rintro ⟨h₀,h₁,h⟩
    obtain ⟨z,t,ht⟩ := rate_exists hp he ha hb f
    obtain ⟨hz,hz'⟩ := ht.interior hp he hf ha hb
    have heq : z=c := by
      by_contra hn
      exact (h z hz.le hz'.le).not_gt (ht.unique hp he hf ha hb (supports hp hβ) h₀ h₁ hn)
    exact ⟨t,heq ▸ ht⟩
  rintro ⟨t,ht⟩
  obtain ⟨hz,hz'⟩ := ht.interior hp he hf ha hb
  refine ⟨hz.le,hz'.le,?_⟩
  intro d hd hd'
  by_cases hn : c=d
  · rw [hn]
  exact (ht.unique hp he hf ha hb (supports hp hβ) hd hd' hn).le

theorem crossed (hp : 2 ≤ p) (he : 0 < e) (hf : 0 < f) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hl : Best p e 1 β a b c) (hr : Best p f 1 β b a d) :
    Ratios p e f c d a b := by
  obtain ⟨u,hu⟩ := (best_iff hp he (by decide) ha hb hβ).mp hl
  obtain ⟨v,hv⟩ := (best_iff hp hf (by decide) hb ha hβ).mp hr
  obtain ⟨h₁,h₂⟩ := hu.interior hp he (by decide) ha hb
  obtain ⟨h₃,h₄⟩ := hv.interior hp hf (by decide) hb ha
  exact ⟨ha,hb,h₁,h₃,h₂,h₄,hu.long_side hp he ha hb,hv.long_side hp hf hb ha⟩

end TriplePrice.Charged.Bands
