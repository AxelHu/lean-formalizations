import EMLayer
import Mathlib.Data.Finset.Prod

/-! # A repeated level in every four term relation -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- One need not estimate gaps between distinct smooth numbers.
The least exponent cannot occur just once. -/
theorem no_single {b a w x y z j k l : ℕ} (hb : 1 < b)
    (hw : ∃ t, w = b^a*t ∧ Nat.Coprime b t)
    (hx : b^j ∣ x) (hy : b^k ∣ y) (hz : b^l ∣ z)
    (he : w+x = y+z) (hh : a < j ∧ a < k ∧ a < l) : False := by
  obtain ⟨t,rfl,ht⟩ := hw
  have hd : b^(a+1) ∣ b^a * t :=
    (Nat.dvd_add_iff_left (dvd_trans (pow_dvd_pow b hh.1) hx)).mpr (by
      rw [he]
      exact dvd_add (dvd_trans (pow_dvd_pow b hh.2.1) hy)
        (dvd_trans (pow_dvd_pow b hh.2.2) hz))
  rw [pow_succ] at hd
  have := ht.eq_one_of_dvd (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega) _) hd)
  omega

def level (b n a : ℕ) : Prop := ∃ t, n = b^a*t ∧ Nat.Coprime b t

theorem level.divides {b n a : ℕ} (h : level b n a) : b^a ∣ n :=
  h.imp (fun _ ht => ht.1)

theorem repeated {b w x y z i j k l : ℕ} (hb : 1 < b)
    (hw : level b w i) (hx : level b x j) (hy : level b y k) (hz : level b z l)
    (he : w+x = y+z) : i=j ∨ i=k ∨ i=l ∨ j=k ∨ j=l ∨ k=l := by
  have h₁ : ¬ (i < j ∧ i < k ∧ i < l) := no_single hb hw hx.divides hy.divides hz.divides he
  have h₂ : ¬ (j < i ∧ j < k ∧ j < l) := no_single hb hx hw.divides hy.divides hz.divides ((add_comm x w).trans he)
  have h₃ : ¬ (k < l ∧ k < i ∧ k < j) := no_single hb hy hz.divides hw.divides hx.divides he.symm
  have h₄ : ¬ (l < k ∧ l < i ∧ l < j) := no_single hb hz hy.divides hw.divides hx.divides ((add_comm z y).trans he.symm)
  omega

def pairs (s : Finset ℕ) (f : ℕ → ℕ) :=
  (s ×ˢ s).filter fun p => f p.1 = f p.2

theorem pairs_cap {s : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hs : ∀ i ∈ s, (s.filter fun j => f i = f j).card ≤ M) :
    (pairs s f).card ≤ s.card * M := by
  refine le_trans (b := (s.biUnion fun i =>
    (s.filter fun j => f i = f j).image fun j => (i,j)).card) (card_le_card ?_)
    (card_biUnion_le.trans ?_)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,he⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩,rfl⟩⟩
  · rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun i h => card_image_le.trans (hs i h))

end Empirical
