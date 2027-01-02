module
public import PrefixChoice.ExcessBound

/-!
# From the single-letter prices to contractions and power laws
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {g : ℕ → ℝ} {σ a b c t δ p : ℝ}

/-- The price of a pruned tree, counting only the part after the first
split. The test is required for every nonempty sublist. -/
def Prices (T : Finset (ℕ → α)) (n : ℕ) (g : ℕ → ℝ) (σ : ℝ) :=
  ∀ S ⊆ T, ∑ i ∈ range n,
    (if 2 ≤ #(nodes S (i+1)) then g #(nodes S (i+1)) - σ * #(nodes S (i+1)) else 0) ≤ 0

theorem Prices.linear (h : Prices T n g σ) (hc : 0 < c)
    (hl : ∀ k : ℕ, 2 ≤ k →
      c * ((k-r:ℕ) : ℝ) ≤ b * ((k-1:ℕ) : ℝ) + (g k - σ*k))
    (hr : 2 ≤ r) : Contracts T n r (b/c) := by
  intro S hs
  have ha (k : ℕ) :
      c * ((k-r:ℕ) : ℝ) ≤ b * ((k-1:ℕ) : ℝ) +
        (if 2 ≤ k then g k - σ*k else 0) := by
    by_cases hk : 2 ≤ k
    · simpa only [ite_eq_left hk] using hl k hk
    · simp [hk,show k-r=0 by omega,show k-1=0 by omega]
  have hv := sum_le_sum (s := range n) fun i _ => ha #(nodes S (i+1))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hv
  rw [work,work,Nat.cast_sum,Nat.cast_sum,div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
  exact hv.trans (add_le_of_nonpos_right (h S hs))

theorem Prices.small_rate (h : Prices T n g σ) (hr : 2 ≤ r)
    (hs : 0 < σ) (hc : σ < c)
    (hg : ∀ k : ℕ, 2 ≤ k → c * ((k-r:ℕ):ℝ) ≤ g k) :
    Contracts T n r (2*σ/(c+σ)) := by
  refine h.linear (by linarith) (fun k hk => ?_) hr
  have ha : ((k-r:ℕ):ℝ) ≤ (k:ℝ)-2 := by
    rw [← Nat.cast_ofNat,← Nat.cast_sub hk]
    exact_mod_cast Nat.sub_le_sub_left hr k
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  nlinarith only [hg k hk,mul_le_mul_of_nonneg_left ha hs.le]

theorem Prices.high_rate (h : Prices T n g σ) (ht : σ < t)
    (hb : 2 * (t-σ) < b) (hg : ∀ k : ℕ, 2 ≤ k → t*k-b ≤ g k) :
    Contracts T n 2 ((b-2*(t-σ))/(b-(t-σ))) := by
  refine h.linear (by linarith) (fun k hk => ?_) le_rfl
  rw [Nat.cast_sub hk,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,Nat.cast_ofNat]
  linarith only [hg k hk]

theorem work_crude (T : Finset (ℕ → α)) (n r : ℕ) :
    work T n 1 ≤ work T n r + n * (r-1) := by
  unfold work
  have h (i : ℕ) : #(nodes T (i+1)) - 1 ≤ #(nodes T (i+1)) - r + (r-1) := by omega
  have he := sum_le_sum (s := range n) fun i _ => h i
  rw [sum_add_distrib,sum_const,card_range] at he
  simpa using he

theorem Contracts.polynomial (h : Contracts T n r δ) (hr : 2 ≤ r)
    (hp : 1 ≤ p) (hl : 0 < δ) (hu : δ < 1) (hc : δ * (r:ℝ)^p = (r:ℝ)) :
    let V := 2*(r:ℝ)/(1-δ)
    (#(nodes T n) : ℝ)^p ≤ (V^p+V) * ((n:ℝ) * (r-1:ℕ) / (1-δ)) + 2 := by
  intro V
  have hv : 0 ≤ V := div_nonneg (by positivity) (by linarith)
  have he : (work T n 1:ℝ) ≤ work T n r + (n:ℝ) * (r-1:ℕ) := by
    exact_mod_cast work_crude T n r
  refine (h.with_constant hr hp hl hu hc).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  rw [le_div_iff₀ (by linarith : 0 < 1-δ)]
  linarith only [he,h T (Subset.refl _)]

end PrefixChoice.Window
