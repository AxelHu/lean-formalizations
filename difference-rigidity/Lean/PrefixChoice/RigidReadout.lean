module
public import PrefixChoice.RigidAxes

/-!
# Recovering factor coordinates using three copies of each letter
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

variable {T : Channel ι 𝕜} {J Ω : Type} [Fintype J]

/-- A pair of copies from the same slot. Only off-diagonal
pairs of positions are used. -/
structure Readout (T : Channel ι 𝕜) (J Ω : Type) [Fintype J] where
  letter : Ω → ι
  fresh : ∀ a i j, ∃ u, letter u = a ∧ u ≠ i ∧ u ≠ j
  onto : Function.Surjective letter
  scalar : 𝕜
  pair : J → Ω → Ω → 𝕜[X]
  prod : ∀ i j, i ≠ j →
    T.K (letter i) (letter j) = C scalar * ∏ f, pair f i j
  swap : ∀ f i j, pair f i j = pair f j i
  third : ∀ f i j k, i ≠ j → i ≠ k → j ≠ k →
    eval 1 (pair f i j) ≠ 0 → pair f i k = pair f j k

namespace Readout

variable (R : Readout T J Ω)

theorem repeat_nonzero (f : J) {i j : Ω} (h : i ≠ j)
    (he : R.letter i = R.letter j) : eval 1 (R.pair f i j) ≠ 0 := by
  have ht := T.diag (R.letter i) (R.letter j)
  rw [R.prod _ _ h,eval_mul,eval_prod,ite_eq_left he] at ht
  intro hz
  rw [prod_eq_zero (mem_univ f) hz,mul_zero] at ht
  exact zero_ne_one ht

theorem same_first (f : J) {u w k : Ω} (hu : u ≠ k) (hw : w ≠ k)
    (he : R.letter u = R.letter w) : R.pair f u k = R.pair f w k := by
  by_cases h : u = w
  · rw [h]
  exact R.third f u w k h hu hw (R.repeat_nonzero f h he)

theorem same_pair (f : J) {i j u w : Ω} (ho : i ≠ j) (ht : u ≠ w)
    (hl : R.letter i = R.letter u) (hr : R.letter j = R.letter w) :
    R.pair f i j = R.pair f u w := by
  obtain ⟨k,hk,hj,hw⟩ := R.fresh (R.letter i) j w
  rw [R.same_first f ho hj hk.symm, R.swap f k j, R.same_first f hj.symm hw.symm hr,
    R.swap f w k, R.same_first f hw ht (hk.trans hl)]

theorem apart (x y : ι) : ∃ a : Ω × Ω,
    a.1 ≠ a.2 ∧ R.letter a.1 = x ∧ R.letter a.2 = y := by
  obtain ⟨i,hi⟩ := R.onto x
  obtain ⟨j,hj,hne,_⟩ := R.fresh y i i
  exact ⟨(i,j),hne.symm,hi,hj⟩

def kernel (f : J) (x y : ι) : 𝕜[X] :=
  R.pair f (R.apart x y).choose.1 (R.apart x y).choose.2

theorem descends (f : J) {i j : Ω} (h : i ≠ j) :
    R.pair f i j = R.kernel f (R.letter i) (R.letter j) := by
  obtain ⟨ht,hl,hr⟩ := (R.apart (R.letter i) (R.letter j)).choose_spec
  exact R.same_pair f h ht hl.symm hr.symm

theorem symmetric (f : J) (x y : ι) : R.kernel f x y = R.kernel f y x := by
  obtain ⟨⟨i,j⟩,h,rfl,rfl⟩ := R.apart x y
  rw [← R.descends f h,← R.descends f (Ne.symm h),R.swap]

theorem expression (x y : ι) :
    T.K x y = C R.scalar * ∏ j, R.kernel j x y := by
  obtain ⟨⟨i,j⟩,h,rfl,rfl⟩ := R.apart x y
  rw [R.prod i j h]
  exact congrArg _ (prod_congr rfl (fun f _ => R.descends f h))

end Readout

end PrefixChoice.Rigid
