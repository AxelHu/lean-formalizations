module

public import CommutingLifts.LieVerticesKlyRotate

/-!
# A factored formula for the Dynkin action on all descent weights
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}


def weighted (n : ℕ) (q : ℕ → K) (k : ℕ) : GroupRing K n :=
  encode (wordWeight q k)

theorem initial_weight (q : ℕ → K) (g : Sn n) : wordWeight q 1 g = 1 := by
  apply prod_eq_one
  intro i hi
  exact ite_eq_right (not_le.mpr (mem_Ioc.mp (peak_mem g hi)).1)

theorem level_product (q : ℕ → K) (g : Sn n) (m : ℕ) (hm : m < n) :
    (omegaAux K n m * weighted n q (m+1)).coeff g =
      ∏ k ∈ Ioc 1 (m+1), difference q k g := by
  induction m with
  | zero =>
    rw [omegaAux,one_mul,weighted,encode_apply,initial_weight]
    simp
  | succ m ih =>
    rw [omegaAux,mul_assoc,prod_Ioc_succ_top (by omega : 1 ≤ m+1),← ih (by omega)]
    refine extract m _ _ (difference q (m+2)) ?_ ?_ g
    · intro v
      rw [diff_coeff,weighted,weighted,encode_apply,encode_apply,encode_apply,
        rotated_step q (by omega),word_step,difference,mul_sub]
    intro j hj hb v
    exact stable_diff q (by omega) (by omega) (by omega) v

theorem coeff_product (hn : 1 ≤ n) (q : ℕ → K) (g : Sn n) :
    (omegaElement K n * weighted n q n).coeff g = ∏ k ∈ Ioc 1 n, difference q k g := by
  have h := level_product q g (n-1) (by omega)
  rw [Nat.sub_add_cancel hn] at h
  exact h

theorem all_edges (q : ℕ → K) (g : Sn n) :
    (weighted n q n).coeff g = ∏ i ∈ Ico 1 n, edge (q i) (atPos g i) (atPos g (i+1)) := by
  rw [weighted,encode_apply,wordWeight]
  apply prod_congr rfl
  intro i hi
  exact ite_eq_left (mem_Ioc.mp (peak_mem g hi)).2

theorem rising_identity (g : Sn n)
    (h : ∀ i ∈ Ico 1 n, atPos g i < atPos g (i+1)) : g = 1 := by
  have gap (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
      atPos g a + b ≤ atPos g b + a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      have := h b (mem_Ico.mpr (by omega))
      have := ih (by omega)
      omega
  ext x
  have hx := mem_Icc.mp x.property
  have ha := gap 1 x.val le_rfl hx.1 hx.2
  have hb := gap x.val n hx.1 hx.2 le_rfl
  have h₁ := mem_Icc.mp (pos_mem (i := 1) g (mem_Icc.mpr (by omega)))
  have h₂ := mem_Icc.mp (pos_mem (i := n) g (mem_Icc.mpr (by omega)))
  have he : atPos g x.val = x.val := by omega
  rw [atPos,Perm.ofSubtype_apply_of_mem g x.property] at he
  exact he

end
end CommutingLifts.LieVertices.Kly
