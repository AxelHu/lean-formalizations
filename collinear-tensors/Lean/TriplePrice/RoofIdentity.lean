module
public import TriplePrice.BlockContent

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


variable {γ : A → Γ}

theorem normalized_error (m : A → ℝ) {ξ : A → ℝ} (h : ξ ∈ laws A)
    (N n : ℕ) (hn : 0 < n) (he : ∑ a, counts N ξ a = n) :
    (n : ℝ) * |content m (empirical n (counts N ξ)) - content m ξ| ≤
      ∑ a, |m a - content m ξ| := by
  have hf : ξ ∈ fibre (fun a (_ : Unit) => m a) (fun _ => content m ξ) := ⟨h,rfl⟩
  exact coordinate_error hf N n hn he ()

/-- From a law at the required mean build actual totals approaching the
mean and certifying its prescribed content, with all letters present. -/
theorem near_content (γ : A → Γ) (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    {ξ : A → ℝ} (hξ : ξ ∈ fibre (fun a => δ (γ a)) μ) (m : A → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Block γ, error (average δ b) μ < ε ∧ content m ξ < blockContent m b + ε := by
  let z := fun a => δ (γ a)
  let C := ∑ a, |m a - content m ξ|
  obtain ⟨N,hN⟩ := exists_nat_gt (max (mass z μ) C / ε)
  have h₀ := (div_lt_iff₀ hε).mp hN
  have hN' : (0 : ℝ) < N := pos_of_mul_pos_left
    ((mass_nonneg z μ).trans_lt ((le_max_left _ _).trans_lt h₀)) hε.le
  let n := ∑ a, counts N ξ a
  have hn : (N : ℝ) ≤ n := by exact_mod_cast at_least N hξ.1
  have hp : 0 < n := by exact_mod_cast hN'.trans_le hn
  let b : Block γ := from_counts γ _ hp
  have hc : center z (empirical n (counts N ξ)) = average δ b :=
    center_total δ b (m := counts N ξ) rfl
  have h₁ : (n : ℝ) * error (average δ b) μ ≤ mass z μ := by
    rw [← hc, error, mul_sum]
    exact sum_le_sum fun j _ => coordinate_error hξ N n hp rfl j
  have h₂ := normalized_error m hξ.1 N n hp rfl
  have h₃ := h₀.trans_le (mul_le_mul_of_nonneg_right hn hε.le)
  have h₄ : |content m (empirical n (counts N ξ)) - content m ξ| < ε :=
    lt_of_mul_lt_mul_left (h₂.trans_lt ((le_max_right _ _).trans_lt h₃)) (Nat.cast_nonneg _)
  refine ⟨b,lt_of_mul_lt_mul_left (h₁.trans_lt ((le_max_left _ _).trans_lt h₃))
    (Nat.cast_nonneg _), ?_⟩
  have h₅ : content m (empirical n (counts N ξ)) ≤ blockContent m b :=
    (block_max m b).2 _ ⟨rfl,rfl⟩
  linarith only [h₅, (abs_lt.mp h₄).1]

theorem roof_identity (γ : A → Γ) (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (hq : (fibre (fun a => δ (γ a)) μ).Nonempty) (m : A → ℝ) :
    profile (fun b : Block γ => error (average δ b) μ) (blockContent m) =
      roof (fun a => δ (γ a)) μ m := by
  let d := fun b : Block γ => error (average δ b) μ
  have hb := costs_bounded (γ := γ) m
  apply le_antisymm ((block_upper δ μ hq m).profile_le (approach γ δ μ hq) hb)
  obtain ⟨ξ,hξ,he⟩ := (maximize hq m).1
  rw [← he]
  by_contra! h
  let t := (content m ξ - profile d (blockContent m)) / 3
  have ht : 0 < t := div_pos (sub_pos.mpr h) (by linarith)
  obtain ⟨r,hr,hu⟩ := profile_upper hb d t ht
  obtain ⟨b,h₁,h₂⟩ := near_content γ δ μ hξ m (lt_min ht hr)
  have h₃ := hu b (lt_min_iff.mp h₁).2
  have h₄ := min_le_left t r
  change profile d (blockContent m) < content m ξ at h
  unfold t at h₂ h₃ h₄
  linarith only [h,h₂,h₃,h₄]

end TriplePrice.Mean
