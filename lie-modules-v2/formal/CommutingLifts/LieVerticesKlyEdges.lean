module

public import CommutingLifts.LieVerticesKlyProduct

/-!
# The adjacent-maximum criterion and a uniform ratio of coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}


theorem zero_word (n : ℕ) : weighted n (0 : ℕ → K) n = 1 := by
  ext g
  rw [all_edges,MonoidAlgebra.one_def,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · rename_i he
    subst g
    simp [one_pos,edge]
  rename_i hg
  obtain ⟨i,hi,h⟩ : ∃ i ∈ Ico 1 n, ¬atPos g i < atPos g (i+1) := by
    by_contra! h
    exact hg (rising_identity g h)
  have hn := (neighbours g hi).2.2
  exact prod_eq_zero hi (by rw [edge,ite_eq_left (by omega)]; rfl)

theorem zero_product (hn : 1 ≤ n) (g : Sn n) :
    (omegaElement K n).coeff g = ∏ k ∈ Ioc 1 n, difference (0 : ℕ → K) k g := by
  rw [← coeff_product hn,zero_word,mul_one]

theorem missing_zero (q : ℕ → K) (g : Sn n) (hk : k ∉ (Ico 1 n).image (peak g)) :
    difference q k g = 0 := by
  unfold difference ascending reversed
  apply sub_eq_zero.mpr
  apply prod_congr rfl
  intro i hi
  have h : peak g i ≠ k := fun e => hk (mem_image.mpr ⟨i,hi,e⟩)
  rw [ite_eq_right h,ite_eq_right h]

theorem single_edge (q : ℕ → K) (g : Sn n) (h : Set.InjOn (peak g) ↑(Ico 1 n))
    {i : ℕ} (hi : i ∈ Ico 1 n) :
    difference q (peak g i) g =
      edge (q i) (atPos g i) (atPos g (i+1)) - edge (q i) (atPos g (i+1)) (atPos g i) := by
  have other (a : ℕ → K) :
      (∏ j ∈ Ico 1 n, if peak g j = peak g i then a j else 1) = a i := by
    rw [prod_eq_single_of_mem i hi]
    · exact ite_eq_left rfl
    intro j hj hn
    exact ite_eq_right fun e => hn (h hj hi e)
  exact congrArg₂ (· - ·) (other fun j => edge (q j) (atPos g j) (atPos g (j+1)))
    (other fun j => edge (q j) (atPos g (j+1)) (atPos g j))

theorem single_factor (q : ℕ → K) (g : Sn n) (h : Set.InjOn (peak g) ↑(Ico 1 n))
    {i : ℕ} (hi : i ∈ Ico 1 n) :
    difference q (peak g i) g = (1-q i) * difference 0 (peak g i) g := by
  rw [single_edge _ _ h hi,single_edge _ _ h hi]
  have hn := (neighbours g hi).2.2
  simp only [edge,Pi.zero_apply]
  split_ifs <;> first | omega | ring

theorem peak_injective (g : Sn n) (h : (Ico 1 n).image (peak g) = Ioc 1 n) :
    Set.InjOn (peak g) ↑(Ico 1 n) := by
  apply card_image_iff.mp
  rw [h,Nat.card_Ioc,Nat.card_Ico]

end
end CommutingLifts.LieVertices.Kly
