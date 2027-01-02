import EMReverseEstimate

/-! # A direct bound for the rank two shell with no input from smaller shells -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

theorem low_load (s : Finset ℕ) {b : ℕ} (hb : 0 < b) (a : ℕ) :
    loadAt s (low b) b a ≤ 1 := by
  have hs : s.image (low b a) ⊆ range (b^a) := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hw := (card_le_card hs).trans (card_range _).le
  apply (div_le_one (show 0 < (b:ℝ)^a by positivity)).mpr
  exact_mod_cast hw

theorem low_words (s : Finset ℕ) {b n : ℕ} (hs : ∀ u ∈ s, u < b^n) :
    loadAt s (low b) b n = (s.card:ℝ) / (b:ℝ)^n := by
  have h : s.image (low b n) = s := by
    calc
      _ = s.image id := image_congr (fun u hu => Nat.mod_eq_of_lt (hs u hu))
      _ = s := image_id
  rw [loadAt,h]

theorem two (s : Finset ℕ) (F : ℕ → Finset ℕ) {b n L M : ℕ} {γ w Y : ℝ}
    (r : ℝ) (I : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℝ) (A : ℕ → ℕ)
    (hb : 0 < b) (hL : 0 < L) (hw : 0 ≤ w) (hg : 0 ≤ γ)
    (hp : (M:ℝ)/(b:ℝ)^L ≤ Real.exp (-γ * (w * L)))
    (hi : ∀ k, L ≤ k → k ≤ n → (I k).Nonempty)
    (ha : ∀ k, L ≤ k → k ≤ n → 0 < A k)
    (hcop : ∀ k, L ≤ k → k ≤ n → ∀ q ∈ I k, Nat.Coprime q b)
    (hm : ∀ k, L ≤ k → k ≤ n → ∀ q ∈ I k, (I k).card * (T k q).card ≤ A k * M)
    (hh : ∀ u ∈ s, ∀ k ∈ F u, L ≤ k → A k ≤ ((I k).filter fun q =>
      meets (T k q) (arc (b^k) (b^(k-L)) q (low b k u) r)).card)
    (hs : ∀ u ∈ s, u < b^n)
    (hn : ∀ x ∈ s, (F x).Nonempty) (hr : ∀ x ∈ s, ∀ i ∈ F x, i ≤ n)
    (hy : ∀ x ∈ s, Y+w < w*(F x).card) :
    (s.card:ℝ) / (b:ℝ)^n ≤ header n L * Real.exp (-γ * (Y - 2*w*L)) := by
  rw [← low_words s hs]
  have hbound : ∀ x ∈ s, w*(F x).card ≤ w*(n+1) := by
    intro x hx
    apply mul_le_mul_of_nonneg_left _ hw
    have h : F x ⊆ range (n+1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hr x hx i hi))
    exact_mod_cast ((card_le_card h).trans (card_range _).le)
  rw [← one_mul (Real.exp _)]
  apply reverse_count s F (fun _ _ => 0) 0 r I T A hb hL hw hg zero_le_one hp
    hi ha hcop hm hh hn hr (fun _ _ _ _ => le_rfl) hbound
  · intro x hx
    simp only [retained,zero_add,Nat.cast_zero,one_mul,pow_one,pow_zero,
      sum_const, nsmul_eq_mul,mul_one]
    exact lt_of_le_of_lt (sub_le_self _ (le_max_left _ _)) (hy x hx)
  · intro a _ c t _ hh'
    by_cases ht : t.Nonempty
    · obtain ⟨u,hu⟩ := ht
      have hc : c ≤ 0 := (hh' u hu).2
      rw [one_mul]
      exact (low_load _ hb _).trans
        (Real.one_le_exp (by nlinarith : 0 ≤ -γ*c))
    · rw [not_nonempty_iff_eq_empty.mp ht]
      simp only [loadAt,image_empty,card_empty,Nat.cast_zero,zero_div]
      positivity

end Empirical
