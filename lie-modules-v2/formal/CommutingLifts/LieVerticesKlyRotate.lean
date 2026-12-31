module

public import CommutingLifts.LieVerticesKlyExtract

/-!
# Local comparisons at the largest adjacent letter
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}


theorem stable_edge {a b : ℕ} (q : K) (hj : 1 ≤ j) (hk : j < k) :
    (if max (raiseAt j a) (raiseAt j b) = k then edge q (raiseAt j a) (raiseAt j b) else 1) =
    (if max a b = k then edge q a b else 1) := by
  unfold edge raiseAt
  grind

theorem stable_diff (q : ℕ → K) (hj : 1 ≤ j) (hk : j < k) (hn : k ≤ n) (g : Sn n) :
    difference q k ((cycle n j)⁻¹*g) = difference q k g := by
  unfold difference ascending reversed peak
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨ha,hb,_⟩ := neighbours g hi
    rw [rotate_left ⟨hj,by omega⟩ g ha.1,rotate_left ⟨hj,by omega⟩ g hb.1]
    exact stable_edge _ hj hk
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨ha,hb,_⟩ := neighbours g hi
  rw [rotate_left ⟨hj,by omega⟩ g ha.1,rotate_left ⟨hj,by omega⟩ g hb.1,max_comm,
    max_comm (atPos g i)]
  exact stable_edge _ hj hk

theorem rise_edge {a b : ℕ} (q : K) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    (if max (raiseAt (k+1) a) (raiseAt (k+1) b) ≤ k+1 then
      edge q (raiseAt (k+1) a) (raiseAt (k+1) b) else 1) =
    (if max a b ≤ k then edge q a b else 1) *
      (if max a b = k+1 then edge q b a else 1) := by
  unfold edge raiseAt
  grind

theorem word_step (q : ℕ → K) (k : ℕ) (g : Sn n) :
    wordWeight q (k+1) g = wordWeight q k g * ascending q (k+1) g := by
  rw [wordWeight,wordWeight,ascending,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

theorem rotated_step (q : ℕ → K) (hk : k+1 ≤ n) (g : Sn n) :
    wordWeight q (k+1) ((cycle n (k+1))⁻¹*g) =
      wordWeight q k g * reversed q (k+1) g := by
  rw [wordWeight,wordWeight,reversed,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  obtain ⟨ha,hb,hab⟩ := neighbours g hi
  unfold peak
  rw [rotate_left ⟨by omega,hk⟩ g ha.1,rotate_left ⟨by omega,hk⟩ g hb.1]
  exact rise_edge _ ha.1 hb.1 hab

end
end CommutingLifts.LieVertices.Kly
