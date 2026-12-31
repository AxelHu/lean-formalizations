import InverseDepth

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

namespace Depth
variable (W : Depth)

def slope (j : ℕ) : ℝ := W.w (j+1) - W.w j
def speed (j : ℕ) : ℝ := 1 / W.slope j

theorem slope_pos (j : ℕ) : 0 < W.slope j := by
  unfold slope
  linarith [W.step j]

theorem accumulate {i n : ℕ} (hi : i ≤ n) {l u : ℝ}
    (h : ∀ j, i ≤ j → j < n → l ≤ W.speed j ∧ W.speed j ≤ u) :
    l * (W.w n - W.w i) ≤ (n : ℝ) - i ∧
      (n : ℝ) - i ≤ u * (W.w n - W.w i) := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨hl,hu⟩ := ih (fun j h₁ h₂ => h j h₁ (by omega))
    obtain ⟨h₁,h₂⟩ := h n hn (Nat.lt_succ_self _)
    have h₃ := (le_div_iff₀ (W.slope_pos n)).mp h₁
    have h₄ := (div_le_iff₀ (W.slope_pos n)).mp h₂
    unfold slope at h₃ h₄
    rw [Nat.cast_succ]
    constructor <;> linarith

theorem compare {i n : ℕ} (hi : i ≤ n) (hn : 0 < n)
    {l u ε : ℝ} (hl : l ≤ 1) (hu : 0 ≤ u)
    (h₀ : W.w i ≤ ε * (n : ℝ))
    (h : ∀ j, i ≤ j → j < n → l ≤ W.speed j ∧ W.speed j ≤ u) :
    l - ε ≤ W.fraction n ∧ W.fraction n ≤ u + ε := by
  obtain ⟨h₁,h₂⟩ := W.accumulate hi h
  have hn' : 0 < (n : ℝ) := by positivity
  have hp := hn'.trans_le (W.lower n)
  have hi' := (Nat.cast_nonneg i).trans (W.lower i)
  have he := nonneg_of_mul_nonneg_left (hi'.trans h₀) hn'
  have hc := h₀.trans (mul_le_mul_of_nonneg_left (W.lower n) he)
  unfold fraction
  constructor
  · rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hl hi',Nat.cast_nonneg (α := ℝ) i]
  · rw [div_le_iff₀ hp]
    linarith [mul_nonneg hu hi', W.lower i]

def LongBlocks (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ i n : ℕ, N ≤ n ∧ i ≤ n ∧ W.w i ≤ ε * n ∧
    ∀ j, i ≤ j → j < n → a - ε ≤ W.speed j ∧ W.speed j ≤ a + ε

theorem long_fraction {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : W.LongBlocks a) (ε : ℝ) (he : 0 < ε) :
    ∃ᶠ n in atTop, a - ε ≤ W.fraction n ∧ W.fraction n ≤ a + ε := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i,n,hn,hi,h₀,h₁⟩ := h (ε/2) (by positivity) (N+1)
  have h₂ := W.compare hi (by omega : 0 < n) (by linarith : a - ε/2 ≤ 1)
    (by linarith : 0 ≤ a + ε/2) h₀ h₁
  exact ⟨n,by omega,by linarith [h₂.1],by linarith [h₂.2]⟩

theorem ends {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, l - ε ≤ W.speed j ∧ W.speed j ≤ u + ε)
    (hL : W.LongBlocks l) (hU : W.LongBlocks u) :
    Endpoints W.fraction l u := by
  have bounds (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, l - ε ≤ W.fraction n ∧ W.fraction n ≤ u + ε := by
    have hp : 0 < ε/2 := by positivity
    obtain ⟨i,hi⟩ := eventually_atTop.mp (h _ hp)
    filter_upwards [eventually_ge_atTop i, eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (W.w i / (ε/2)))]
      with n hn hn' ht
    have h₀ : W.w i ≤ ε/2 * (n : ℝ) := (div_le_iff₀' hp).mp ht
    have h₁ := W.compare hn hn' (by linarith : l - ε/2 ≤ 1)
      (by linarith : 0 ≤ u + ε/2) h₀ (fun j hj _ => hi j hj)
    exact ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  exact ⟨fun ε he => (bounds ε he).mono fun _ t => t.1,
    fun ε he => (bounds ε he).mono fun _ t => t.2,
    fun ε he => (W.long_fraction hl (hlu.trans hu) hL ε he).mono fun _ t => t.2,
    fun ε he => (W.long_fraction (hl.trans hlu) hu hU ε he).mono fun _ t => t.1⟩
end Depth
end FlagRecovery.Smooth
