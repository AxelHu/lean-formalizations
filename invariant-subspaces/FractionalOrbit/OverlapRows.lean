module
public import FractionalOrbit.TightChain

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Intersection increments along a nested flag respect inclusion in the other argument. -/
theorem rank_increment_mono {C U A B : Submodule K V} (hCU : C ≤ U) (hBA : B ≤ A) :
    finrank K (C ⊓ A : Submodule K V) - finrank K (C ⊓ B : Submodule K V) ≤
    finrank K (U ⊓ A : Submodule K V) - finrank K (U ⊓ B : Submodule K V) := by
  have hi : (C ⊓ A) ⊓ (U ⊓ B) = C ⊓ B := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
    · exact le_inf (inf_le_inf_left _ hBA) (inf_le_inf_right _ hCU)
  have hs : (C ⊓ A) ⊔ (U ⊓ B) ≤ U ⊓ A :=
    sup_le (inf_le_inf_right _ hCU) (inf_le_inf_left _ hBA)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (C ⊓ A) (U ⊓ B)
  rw [hi] at hdim
  have hh := Submodule.finrank_mono hs
  have hc := Submodule.finrank_mono (inf_le_inf_left C hBA)
  have hu := Submodule.finrank_mono (inf_le_inf_left U hBA)
  omega

variable [Fintype ι]

/-- A row certificate stores the increments of a saturated chain. It also
proves, by valuation and induction, that annihilating these increments
annihilates every tight constraint below A. -/
def OverlapRows (U : ι → Submodule K V) (x : ι → ℚ) (A : Submodule K V) : Prop :=
  ∃ (n : ℕ) (rows : Fin n → ι → ℕ) (d : Fin n → ℕ),
    (∀ j, 1 ≤ d j ∧ rowValue x (rows j) = (d j : ℚ)) ∧
    (∑ j, d j = finrank K A) ∧
    (∀ j i, rows j i ≤ d j) ∧
    (∀ i l, finrank K ((U i ⊓ U l) ⊓ A : Submodule K V) ≤
      ∑ j, min (rows j i) (rows j l)) ∧
    (∀ i, ∑ j, rows j i = profile U A i) ∧
    (∀ z : ι → ℚ, (∀ j, rowValue z (rows j) = 0) →
      ∀ C : Submodule K V, C ≤ A → tight U x C → rowValue z (profile U C) = 0)

/-- Choose a tight proper subspace of maximal dimension at every stage.
There is no enumerable-subspace or finite-field hypothesis. -/
theorem overlap_rows_below (U : ι → Submodule K V) (x : ι → ℚ)
    (hx : ∀ i, 0 < x i) (hf : feasible U x)
    (A : Submodule K V) (hA : tight U x A) : OverlapRows U x A := by
  classical
  have H : ∀ n (A : Submodule K V), finrank K A = n → tight U x A →
      OverlapRows U x A := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn hA
      by_cases hbot : A = ⊥
      · subst A
        refine ⟨0, Fin.elim0, Fin.elim0, ?_, by simp, ?_, ?_, ?_, ?_⟩
        · exact fun j => Fin.elim0 j
        · exact fun j => Fin.elim0 j
        · intro i l
          simp
        · intro i
          simp [profile_bot]
        · intro z _ C hC _
          have he : C = ⊥ := le_bot_iff.mp hC
          subst C
          simp [rowValue, profile_bot]
      have hgt : (⊥ : Submodule K V) < A := bot_lt_iff_ne_bot.mpr hbot
      let P : ℕ → Prop := fun k => ∃ B : Submodule K V,
        B < A ∧ tight U x B ∧ finrank K B = k
      have hP0 : P 0 := ⟨⊥, hgt, tight_bot U x, by simp⟩
      let m := Nat.findGreatest P n
      have hm : P m := Nat.findGreatest_spec (Nat.zero_le n) hP0
      obtain ⟨B, hBA, hB, hmB⟩ := hm
      have hsmall : finrank K B < n := by
        rw [← hn]
        exact Submodule.finrank_lt_finrank_of_lt hBA
      have hmax : ∀ C : Submodule K V, C < A → tight U x C →
          finrank K C ≤ finrank K B := by
        intro C hC htC
        rw [hmB]
        exact Nat.le_findGreatest
          (by rw [← hn]; exact Submodule.finrank_mono hC.le)
          (show P (finrank K C) from ⟨C, hC, htC, rfl⟩)
      obtain ⟨k, rows, d, hrows, hdim, hle, hpair, hcols, hann⟩ := ih (finrank K B) hsmall B rfl hB
      let δ : ι → ℕ := fun i => profile U A i - profile U B i
      have hδ (i : ι) : (δ i : ℚ) = (profile U A i : ℚ) - profile U B i :=
        Nat.cast_sub (profile_mono U hBA.le i)
      have hrδ : ∀ z : ι → ℚ, rowValue z δ =
          rowValue z (profile U A) - rowValue z (profile U B) := by
        intro z
        simp_rw [rowValue, hδ, mul_sub, Finset.sum_sub_distrib]
      let D := finrank K A - finrank K B
      have hmassδ : rowValue x δ = (D : ℚ) := by
        rw [hrδ, show rowValue x (profile U A) = (finrank K A : ℚ) from hA,
          show rowValue x (profile U B) = (finrank K B : ℚ) from hB]
        unfold D
        rw [Nat.cast_sub (Submodule.finrank_mono hBA.le)]
      let newRows : Fin (k+1) → ι → ℕ := Fin.lastCases δ rows
      let newD : Fin (k+1) → ℕ := Fin.lastCases D d
      refine ⟨k+1, newRows, newD, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [newD, newRows, Fin.lastCases_last]
          exact ⟨by dsimp [D]; omega, hmassδ⟩
        · simpa [newRows,newD] using hrows i
      · rw [Fin.sum_univ_castSucc]
        simp only [newD, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [hdim]
        dsimp [D]
        omega
      · intro j i
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [newD,newRows,Fin.lastCases_last,δ,D,profile]
          have h := rank_increment_mono (show U i ≤ ⊤ from le_top) hBA.le
          have hAeq : ((⊤ : Submodule K V) ⊓ A) = A := top_inf_eq A
          have hBeq : ((⊤ : Submodule K V) ⊓ B) = B := top_inf_eq B
          rw [hAeq, hBeq] at h
          exact h
        · simpa [newD,newRows] using hle j i
      · intro i l
        rw [Fin.sum_univ_castSucc]
        simp only [newRows,Fin.lastCases_castSucc,Fin.lastCases_last]
        have hi := rank_increment_mono (show U i ⊓ U l ≤ U i from inf_le_left) hBA.le
        have hl := rank_increment_mono (show U i ⊓ U l ≤ U l from inf_le_right) hBA.le
        have hp := hpair i l
        have hAB : finrank K ((U i ⊓ U l) ⊓ B : Submodule K V) ≤
            finrank K ((U i ⊓ U l) ⊓ A : Submodule K V) :=
          Submodule.finrank_mono (inf_le_inf_left _ hBA.le)
        simp only [δ,profile]
        omega
      · intro i
        rw [Fin.sum_univ_castSucc]
        simp only [newRows, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [hcols]
        dsimp [δ]
        have hh := profile_mono U hBA.le i
        omega
      · intro z hz C hCA hCt
        have hzr : ∀ j, rowValue z (rows j) = 0 := by
          intro j
          simpa [newRows] using hz j.castSucc
        have hzδ : rowValue z δ = 0 := by
          simpa [newRows] using hz (Fin.last k)
        by_cases hCB : C ≤ B
        · exact hann z hzr C hCB hCt
        obtain ⟨hCBi, hCBs, hmod⟩ := tight_uncross U x hx hf C B hCt hB
        have he : C ⊔ B = A := by
          have hleA : C ⊔ B ≤ A := sup_le hCA hBA.le
          by_contra hnEq
          have hdim := hmax (C ⊔ B) (lt_of_le_of_ne hleA hnEq) hCBs
          have heq : B = C ⊔ B := Submodule.eq_of_le_of_finrank_eq le_sup_right
            (le_antisymm (Submodule.finrank_mono le_sup_right) hdim)
          exact hCB (by rw [heq]; exact le_sup_left)
        have hroweq (i : ι) : (profile U C i : ℚ) =
            (profile U (C ⊓ B) i : ℚ) + (δ i : ℚ) := by
          have hh := hmod i
          rw [he] at hh
          have hh' : (profile U C i : ℚ) + profile U B i =
              (profile U (C ⊓ B) i : ℚ) + profile U A i := by exact_mod_cast hh
          rw [hδ]
          linarith
        have hh := hann z hzr (C ⊓ B) inf_le_right hCBi
        unfold rowValue at hh hzδ ⊢
        simp_rw [hroweq, mul_add, Finset.sum_add_distrib, hh, hzδ, add_zero]
  exact H _ A rfl hA

/-- A maximum-dimension tight space contains every tight space. -/
theorem overlap_rows_all (U : ι → Submodule K V) (x : ι → ℚ)
    (hx : ∀ i, 0 < x i) (hf : feasible U x) :
    ∃ (A : Submodule K V), tight U x A ∧
      (∀ C, tight U x C → C ≤ A) ∧ OverlapRows U x A := by
  classical
  let P : ℕ → Prop := fun n => ∃ A : Submodule K V, tight U x A ∧ finrank K A = n
  have hP0 : P 0 := ⟨⊥, tight_bot U x, by simp⟩
  let n := Nat.findGreatest P (finrank K V)
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨A, hA, hnA⟩ := hn
  refine ⟨A, hA, ?_, overlap_rows_below U x hx hf A hA⟩
  intro C hC
  obtain ⟨_, hAC, _⟩ := tight_uncross U x hx hf A C hA hC
  have hdim : finrank K (A ⊔ C : Submodule K V) ≤ finrank K A := by
    rw [hnA]
    exact Nat.le_findGreatest (Submodule.finrank_le _) (show P _ from ⟨_, hAC, rfl⟩)
  have he : A = A ⊔ C := Submodule.eq_of_le_of_finrank_eq le_sup_left
    (le_antisymm (Submodule.finrank_mono le_sup_left) hdim)
  rw [he]
  exact le_sup_right


end DotExplore.Packing

end
