import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
A free edge x ⟶ y is an allowed entry (y,x) of the hidden subgroup.
The directed price is defined even for upward steps. The index set is
finite, but neither the weights nor the simple gaps need be distinct.
-/
noncomputable section
namespace FlagRecovery
open Finset

structure Hidden (ι : Type*) [LinearOrder ι] where
  H : ι → ι → Prop
  refl : ∀ i, H i i
  trans : ∀ {i j k}, H i j → H j k → H i k
  forward : ∀ {i j}, H i j → i ≤ j
  height : ι → ℝ
  mono : StrictMono height

namespace Hidden

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (F : Hidden ι)
open scoped Classical

def visible (a b : ι) := a < b ∧ ¬ F.H a b

def span (a b : ι) := F.height b - F.height a

def fee (a b : ι) := if F.visible a b then F.span a b else (0 : ℝ)

def options (x y : ι) := (univ : Finset (ι × ι)).filter fun p =>
  F.H p.1 x ∧ F.H y p.2

theorem peak (x y : ι) : ∃ p ∈ F.options x y,
    ∀ u ∈ F.options x y, F.fee u.1 u.2 ≤ F.fee p.1 p.2 := by
  have ne : (F.options x y).Nonempty :=
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _, F.refl x, F.refl y⟩⟩
  exact exists_max_image (F.options x y) (fun p => F.fee p.1 p.2) ne

def price (x y : ι) := let p := Classical.choose (F.peak x y); F.fee p.1 p.2

theorem upper {x y a b : ι} (left : F.H a x) (right : F.H y b) :
    F.fee a b ≤ F.price x y :=
  (Classical.choose_spec (F.peak x y)).2 (a,b)
    (mem_filter.mpr ⟨mem_univ _,left,right⟩)

theorem attained (x y : ι) : ∃ a b, F.H a x ∧ F.H y b ∧ F.price x y = F.fee a b := by
  let p := Classical.choose (F.peak x y)
  have hp : p ∈ F.options x y := (Classical.choose_spec (F.peak x y)).1
  exact ⟨p.1, p.2, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2, rfl⟩

omit [Fintype ι] in
theorem fee_nonneg (x y : ι) : 0 ≤ F.fee x y := by
  unfold fee
  split
  · rename_i h
    exact sub_nonneg.mpr (F.mono h.1).le
  · exact le_rfl

theorem price_nonneg (x y : ι) : 0 ≤ F.price x y :=
  (F.fee_nonneg x y).trans (F.upper (F.refl x) (F.refl y))

theorem free {x y : ι} (h : F.H x y) : F.price x y = 0 := by
  obtain ⟨a,b,ax,yb,eq⟩ := F.attained x y
  have ab := F.trans (F.trans ax h) yb
  rw [eq, fee, if_neg (fun v => v.2 ab)]

theorem extend {x y a b : ι} (left : F.H a x) (right : F.H y b) :
    F.price a b ≤ F.price x y := by
  obtain ⟨u,v,ua,bv,eq⟩ := F.attained a b
  exact eq.trans_le (F.upper (F.trans ua left) (F.trans right bv))

omit [Fintype ι] in
theorem not_free {x y : ι} (h : ¬ F.H x y) : F.span x y ≤ F.fee x y := by
  by_cases lt : x < y
  · exact le_of_eq (if_pos (show F.visible x y from ⟨lt,h⟩)).symm
  · exact le_trans (sub_nonpos.mpr (F.mono.monotone (le_of_not_gt lt))) (F.fee_nonneg _ _)

/-- The split vertex need not lie between the two endpoints. -/
theorem triangle (x y z : ι) : F.price x z ≤ F.price x y + F.price y z := by
  obtain ⟨u,v,ux,zv,eq⟩ := F.attained x z
  rw [eq]
  by_cases uy : F.H u y
  · exact (F.upper uy zv).trans (le_add_of_nonneg_left (F.price_nonneg x y))
  by_cases yv : F.H y v
  · exact (F.upper ux yv).trans (le_add_of_nonneg_right (F.price_nonneg y z))
  by_cases vis : F.visible u v
  · rw [fee, if_pos vis]
    have a := (F.not_free uy).trans (F.upper ux (F.refl y))
    have b := (F.not_free yv).trans (F.upper (F.refl y) zv)
    unfold span at *
    linarith only [a,b]
  · rw [fee, if_neg vis]
    exact add_nonneg (F.price_nonneg _ _) (F.price_nonneg _ _)

end Hidden
end FlagRecovery
