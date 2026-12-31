module
public import CommutingLifts.LieVerticesIntegralClear

/-!
# A strong contraction on the chains missing the critical flags
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral

variable {D : Type} [PartialOrder D] {l m r : D}

variable (R : Type) [CommRing R]
variable (a : Rule l r) [Fintype D]

def High (x : Chain l r → R) : Prop :=
  ∀ i, i ∉ Set.range a.mate → x i = 0

def Vanishes (x : Chain l r → R) : Prop :=
  ∀ i, a.point i = none → x i = 0

def ClosedUp (a : Rule l r) : Prop :=
  ∀ i j, a.point i = none → i.val ⊆ j.val → a.point j = none

omit [Fintype D] in
theorem High.vanishes {x : Chain l r → R} (hx : High R a x) : Vanishes R a x := by
  intro i hi
  apply hx
  rintro ⟨y,he⟩
  exact (a.free_of_none i hi).2 y he

omit [Fintype D] in
theorem High.lows_zero {x : Chain l r → R} (hx : High R a x) : lows R a x = 0 := by
  funext i
  apply hx i.val
  rintro ⟨j,he⟩
  exact a.apart j (he.symm ▸ i.property)

omit [Fintype D] in
theorem high_of_zero {x : Chain l r → R} (hx : Vanishes R a x) (hz : lows R a x = 0) :
    High R a x := by
  intro i hi
  by_cases h : a.Upper i
  · exact congrFun hz ⟨i,h⟩
  exact hx i (a.none_of_free i h fun j hj => hi ⟨j,hj⟩)

theorem homotopy_high (x : Chain l r → R) : High R a (homotopy R a x) :=
  fun _ h => high_else R a _ h

theorem homotopy_zero {x : Chain l r → R} (h : lows R a x = 0) : homotopy R a x = 0 := by
  rw [homotopy,LinearMap.comp_apply,LinearMap.comp_apply,h,map_zero,map_zero]

theorem homotopy_sq (x : Chain l r → R) : homotopy R a (homotopy R a x) = 0 :=
  homotopy_zero R a (High.lows_zero R a (homotopy_high R a x))

theorem vanishes_d (up : ClosedUp a) {x : Chain l r → R} (hx : Vanishes R a x) :
    Vanishes R a (d R l r x) := by
  intro i hi
  rw [d_apply]
  apply sum_eq_zero
  intro j _
  by_cases h : coefficient i j = 0
  · rw [h,Int.cast_zero,zero_mul]
  rw [hx j (up i j hi (nonzero h).sub),mul_zero]

def reduce (l r : D) (a : Rule l r) : Module.End R (Chain l r → R) :=
  LinearMap.id - (d R l r).comp (homotopy R a) - (homotopy R a).comp (d R l r)

theorem reduce_apply (x : Chain l r → R) :
    reduce R l r a x = x - d R l r (homotopy R a x) - homotopy R a (d R l r x) := rfl

theorem reduce_low (x : Chain l r → R) : lows R a (reduce R l r a x) = 0 := by
  rw [reduce_apply,map_sub,map_sub,clear,sub_self,
    High.lows_zero R a (homotopy_high R a _),sub_self]

theorem reduce_cell (up : ClosedUp a) (x : Chain l r → R) (i : Chain l r)
    (hi : a.point i = none) : reduce R l r a x i = x i := by
  have hz (y : Chain l r → R) := High.vanishes R a (homotopy_high R a y)
  rw [reduce_apply,Pi.sub_apply,Pi.sub_apply,vanishes_d R a up (hz x) i hi,hz _ i hi,
    sub_zero,sub_zero]

theorem reduce_boundary (x : Chain l r → R) :
    d R l r (reduce R l r a x) = reduce R l r a (d R l r x) := by
  rw [reduce_apply,reduce_apply,map_sub,map_sub,d_sq,d_sq,map_zero,sub_zero,sub_zero]

theorem reduce_zero (up : ClosedUp a) {x : Chain l r → R} (hx : Vanishes R a x) :
    reduce R l r a x = 0 := by
  have hi : High R a (reduce R l r a x) :=
    high_of_zero R a (fun i h => (reduce_cell R a up x i h).trans (hx i h)) (reduce_low R a x)
  rw [← high_unique R a _ hi,reduce_boundary]
  exact homotopy_zero R a (reduce_low R a _)

theorem contraction (up : ClosedUp a) {x : Chain l r → R} (hx : Vanishes R a x) :
    d R l r (homotopy R a x) + homotopy R a (d R l r x) = x := by
  have h := reduce_zero R a up hx
  rw [reduce_apply,sub_sub,sub_eq_zero] at h
  exact h.symm

end Flags.Integral

end LieVertices

end
end CommutingLifts
