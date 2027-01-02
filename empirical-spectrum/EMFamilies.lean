import EMSelect
import EMTree
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Counting a union of prefix families at a common scale -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

variable {α β : Type*}

theorem load_mono {s t : Finset α} (h : s ⊆ t) (P : ℕ → α → ℕ) (b n : ℕ) :
    loadAt s P b n ≤ loadAt t P b n := by
  unfold loadAt
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (image_mono _ h))) (by positivity)

theorem family (s : Finset α) (I : Finset β) (f : β → Finset α)
    (P : ℕ → α → ℕ) (b n : ℕ) {C : ℝ}
    (hc : ∀ x ∈ s, ∃ i ∈ I, x ∈ f i)
    (hi : ∀ i ∈ I, loadAt (f i) P b n ≤ C) :
    loadAt s P b n ≤ I.card * C := by
  have h : (s.image (P n)).card ≤ ∑ i ∈ I, ((f i).image (P n)).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi',ht⟩ := hc _ hx
    exact mem_biUnion.mpr ⟨i,hi',mem_image_of_mem _ ht⟩
  have h₁ := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
    (show 0 ≤ (b:ℝ)^n by positivity)
  rw [Nat.cast_sum,div_eq_mul_inv (∑ i ∈ I, (((f i).image (P n)).card:ℝ)),sum_mul] at h₁
  apply h₁.trans
  simpa only [loadAt,div_eq_mul_inv,nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hi

theorem expense {c y w G B q γ : ℝ} {L m : ℕ}
    (hγ : 0 ≤ γ) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (hc : y ≤ c + w*(L*m + (2:ℝ)*L))
    (hq : 0 ≤ q) (hp : q ≤ Real.exp (-γ * (w * L)))
    (hh : G ≤ B * Real.exp (-γ * c)) :
    q^m * G ≤ B * Real.exp (-γ * (y - 2 * w * L)) := by
  calc
    _ ≤ Real.exp (-γ * (w * L)) ^ m * (B * Real.exp (-γ * c)) :=
      mul_le_mul (pow_le_pow_left₀ hq hp m) hh hg (by positivity)
    _ = B * Real.exp (-γ * (c + w*(L*m))) := by
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hb
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hγ)
      linarith

end Empirical
