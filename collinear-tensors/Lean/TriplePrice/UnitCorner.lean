module
public import TriplePrice.Corner
public import TriplePrice.CornerSums
public import Mathlib.Basic.Real.Basic

/-!
# Unit corners with unrelated local orders

A local input is a pair of diagonal-normalized triangular matrices.
Only the order on its own primary labels constrains a matrix. Taking
a coordinate of an exterior power need only use the general minor bound.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Finset Matrix Corner
open scoped Classical

variable {J R : Type*} [Fintype J] [CommRing R]

def UnitChange (a : J → ℝ) (U : Matrix J J R) : Prop :=
  (∀ i, U i i = 1) ∧ (∀ i j, U i j ≠ 0 → a j ≤ a i) ∧
  ∃ r : J → ℕ, ∀ i j, U i j ≠ 0 → i ≠ j → r i < r j

omit [Fintype J] in
theorem UnitChange.component [DecidableEq J] {a : J → ℝ} {U : Matrix J J R} (h : UnitChange a U)
    (S : Finset J) :
    (U.submatrix (fun i : S => (i : J)) (fun i : S => (i : J))).det = 1 := by
  obtain ⟨hd, _, r, hr⟩ := h
  rw [Matrix.det_apply', sum_eq_single (1 : Equiv.Perm S)]
  · simp [hd]
  · intro p _ hp
    by_contra hn
    have hne (j : S) : U (p j) j ≠ 0 := by
      intro h
      exact hn (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) h))
    have hle (j : S) : r (p j) ≤ r j := by
      by_cases h : (p j : J) = j
      · exact le_of_eq (congrArg r h)
      exact (hr _ _ (hne j) h).le
    obtain ⟨i, hi⟩ : ∃ i, (p i : J) ≠ i := by
      by_contra! hg
      exact hp (Equiv.ext fun j => Subtype.ext (hg j))
    have hlt : (∑ j : S, r (p j)) < ∑ j : S, r j :=
      sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hr _ _ (hne i) hi⟩
    exact hlt.ne (Equiv.sum_comp p fun j : S => r j)
  · simp

theorem unit_corner [DecidableEq J] (a b : J → ℝ) (t : ℝ)
    (U B : Matrix J J R) (hU : UnitChange a U) (hB : UnitChange b B) :
    let S := lower (fun j => b j - a j) t
    ((B * U).submatrix (fun i : S => (i : J)) (fun i : S => (i : J))).det = 1 := by
  intro S
  let e := fun i : S => (i : J)
  have hin (i : S) : b (e i) - a (e i) ≤ t := (mem_filter.mp i.property).2
  have hout (j : J) (hj : j ∉ Set.range e) : t < b j - a j := by
    by_contra! hu
    exact hj ⟨⟨j, mem_filter.mpr ⟨mem_univ _, hu⟩⟩, rfl⟩
  rw [principal e Subtype.val_injective a b t hin hout B U hB.2.1 hU.2.1,
    hB.component S, hU.component S, one_mul]

variable [LinearOrder J]

/-- The estimate on one arbitrary coordinate of the exterior map.
The place valuation `v` is the negative log of the scalar absolute value.
At finite places the estimate follows directly from the Smith minima. -/
def MinorTest (v : R → ℝ) (T : Matrix J J R) (s f g : J → ℝ) :=
  ∀ (S : Finset J), (∀ j ∈ S, ∀ k, k ≤ j → k ∈ S) →
    ∀ (r c : S → J), (T.submatrix r c).det ≠ 0 →
      ∑ j ∈ S, s j ≤ v (T.submatrix r c).det + ∑ i : S, (g (r i) - f (c i))

theorem local_cut [Nontrivial R] (v : R → ℝ) (hv : v 1 = 0) (a b s f g : J → ℝ)
    (hs : Monotone (fun j => b j - a j))
    (U B : Matrix J J R) (hU : UnitChange a U) (hB : UnitChange b B)
    (hm : MinorTest v (B * U) s f g) (t : ℝ) :
    ∑ j ∈ lower (fun i => b i - a i) t, s j ≤
      ∑ j ∈ lower (fun i => b i - a i) t, (g j - f j) := by
  let S := lower (fun i => b i - a i) t
  let e := fun i : S => (i : J)
  have hdet : ((B * U).submatrix e e).det = 1 := unit_corner a b t U B hU hB
  have hi : ∀ j ∈ S, ∀ k, k ≤ j → k ∈ S := by
    intro j hj k h
    exact mem_filter.mpr ⟨mem_univ k, (hs h).trans (mem_filter.mp hj).2⟩
  have h := hm S hi e e (hdet.trans_ne one_ne_zero)
  rw [hdet, hv, zero_add] at h
  exact h.trans_eq (Finset.sum_coe_sort S (fun i => g i - f i))

end TriplePrice.Flags
