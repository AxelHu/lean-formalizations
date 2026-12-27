module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def profile (U : ι → Submodule K V) (A : Submodule K V) (i : ι) : ℕ :=
  finrank K (U i ⊓ A : Submodule K V)

variable [Fintype ι]
def rowValue (x : ι → ℚ) (a : ι → ℕ) : ℚ := ∑ i, x i * (a i : ℚ)

noncomputable def feasible (U : ι → Submodule K V) (x : ι → ℚ) : Prop :=
  ∀ A : Submodule K V, rowValue x (profile U A) ≤ (finrank K A : ℚ)

noncomputable def tight (U : ι → Submodule K V) (x : ι → ℚ) (A : Submodule K V) : Prop :=
  rowValue x (profile U A) = (finrank K A : ℚ)

variable [FiniteDimensional K V]

omit [Fintype ι] in
theorem profile_mono (U : ι → Submodule K V) {A B : Submodule K V} (h : A ≤ B)
    (i : ι) : profile U A i ≤ profile U B i :=
  Submodule.finrank_mono (inf_le_inf_left _ h)

omit [Fintype ι] in
theorem profile_super (U : ι → Submodule K V) (A B : Submodule K V) (i : ι) :
    profile U A i + profile U B i ≤ profile U (A ⊓ B) i + profile U (A ⊔ B) i := by
  unfold profile
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U i ⊓ A) (U i ⊓ B)
  have hm := Submodule.finrank_mono (show (U i ⊓ A) ⊔ (U i ⊓ B) ≤ U i ⊓ (A ⊔ B) from
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  have heq : (U i ⊓ A) ⊓ (U i ⊓ B) = U i ⊓ (A ⊓ B) := by ac_rfl
  rw [heq] at h
  omega

omit [Fintype ι] [FiniteDimensional K V] in
theorem profile_bot (U : ι → Submodule K V) (i : ι) : profile U ⊥ i = 0 := by
  unfold profile
  have he : U i ⊓ (⊥ : Submodule K V) = ⊥ := le_bot_iff.mp inf_le_right
  rw [he]
  simp

omit [FiniteDimensional K V] in
theorem tight_bot (U : ι → Submodule K V) (x : ι → ℚ) : tight U x ⊥ := by
  simp [tight, rowValue, profile_bot]

/-- Uncrossing: tight subspaces form a sublattice, and each positive-support
rank coordinate is a genuine valuation on that sublattice. -/
theorem tight_uncross (U : ι → Submodule K V) (x : ι → ℚ)
    (hx : ∀ i, 0 < x i) (hf : feasible U x)
    (A B : Submodule K V) (hA : tight U x A) (hB : tight U x B) :
    tight U x (A ⊓ B) ∧ tight U x (A ⊔ B) ∧
      ∀ i, profile U A i + profile U B i =
        profile U (A ⊓ B) i + profile U (A ⊔ B) i := by
  classical
  have hdim : (finrank K (A ⊔ B : Submodule K V) : ℚ) +
      (finrank K (A ⊓ B : Submodule K V) : ℚ) =
      (finrank K A : ℚ) + (finrank K B : ℚ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B
  have hle : ∀ i : ι,
      x i * ((profile U A i : ℚ) + profile U B i) ≤
          x i * ((profile U (A ⊓ B) i : ℚ) + profile U (A ⊔ B) i) := by
    intro i
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast profile_super U A B i) (hx i).le
  have hs1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle i)
  simp_rw [mul_add, Finset.sum_add_distrib] at hs1
  unfold tight at hA hB ⊢
  unfold feasible at hf
  unfold rowValue at hA hB hf
  have hI := hf (A ⊓ B)
  have hS := hf (A ⊔ B)
  constructor
  · unfold rowValue
    linarith
  constructor
  · unfold rowValue
    linarith
  intro i
  by_contra hi
  have hi' : profile U A i + profile U B i <
        profile U (A ⊓ B) i + profile U (A ⊔ B) i :=
    lt_of_le_of_ne (profile_super U A B i) hi
  have hs2 : (∑ j, x j * ((profile U A j : ℚ) + profile U B j)) <
      ∑ j, x j * ((profile U (A ⊓ B) j : ℚ) + profile U (A ⊔ B) j) := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    refine ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hi') (hx i)
  simp_rw [mul_add, Finset.sum_add_distrib] at hs2
  linarith

/-- A row certificate stores the increments of a saturated chain. It also
proves, by valuation and induction, that annihilating these increments
annihilates every tight constraint below A. -/
def RowCertificate (U : ι → Submodule K V) (x : ι → ℚ) (A : Submodule K V) : Prop :=
  ∃ (n : ℕ) (rows : Fin n → ι → ℕ),
    (∀ j, 1 ≤ rowValue x (rows j)) ∧
    (∀ i, ∑ j, rows j i = profile U A i) ∧
    (∀ z : ι → ℚ, (∀ j, rowValue z (rows j) = 0) →
      ∀ C : Submodule K V, C ≤ A → tight U x C → rowValue z (profile U C) = 0)

/-- Choose a tight proper subspace of maximal dimension at every stage.
There is no enumerable-subspace or finite-field hypothesis. -/
theorem rows_below (U : ι → Submodule K V) (x : ι → ℚ)
    (hx : ∀ i, 0 < x i) (hf : feasible U x)
    (A : Submodule K V) (hA : tight U x A) : RowCertificate U x A := by
  classical
  have H : ∀ n (A : Submodule K V), finrank K A = n → tight U x A →
      RowCertificate U x A := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn hA
      by_cases hbot : A = ⊥
      · subst A
        refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
        · exact fun j => Fin.elim0 j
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
      obtain ⟨k, rows, hrows, hcols, hann⟩ := ih (finrank K B) hsmall B rfl hB
      let δ : ι → ℕ := fun i => profile U A i - profile U B i
      have hδ (i : ι) : (δ i : ℚ) = (profile U A i : ℚ) - profile U B i :=
        Nat.cast_sub (profile_mono U hBA.le i)
      have hrδ : ∀ z : ι → ℚ, rowValue z δ =
          rowValue z (profile U A) - rowValue z (profile U B) := by
        intro z
        simp_rw [rowValue, hδ, mul_sub, Finset.sum_sub_distrib]
      have hmassδ : 1 ≤ rowValue x δ := by
        rw [hrδ, show rowValue x (profile U A) = (finrank K A : ℚ) from hA,
          show rowValue x (profile U B) = (finrank K B : ℚ) from hB]
        have hh : finrank K B + 1 ≤ finrank K A := by omega
        have hh' : (finrank K B : ℚ) + 1 ≤ (finrank K A : ℚ) := by exact_mod_cast hh
        linarith
      let newRows : Fin (k+1) → ι → ℕ := Fin.lastCases δ rows
      refine ⟨k+1, newRows, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa [newRows] using hmassδ
        · simpa [newRows] using hrows i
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
theorem rows_all (U : ι → Submodule K V) (x : ι → ℚ)
    (hx : ∀ i, 0 < x i) (hf : feasible U x) :
    ∃ (A : Submodule K V), tight U x A ∧
      (∀ C, tight U x C → C ≤ A) ∧ RowCertificate U x A := by
  classical
  let P : ℕ → Prop := fun n => ∃ A : Submodule K V, tight U x A ∧ finrank K A = n
  have hP0 : P 0 := ⟨⊥, tight_bot U x, by simp⟩
  let n := Nat.findGreatest P (finrank K V)
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨A, hA, hnA⟩ := hn
  refine ⟨A, hA, ?_, rows_below U x hx hf A hA⟩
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
