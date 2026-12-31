module
public import CommutingLifts.LieVerticesIntegralRetract

/-!
# Graded strong deformation retract over a commutative ring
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

variable {I : Type} (f : I → Chain l r)


def Degree {J : Type} (w : J → ℤ) (n : ℤ) (x : J → R) : Prop :=
  ∀ i, w i ≠ n → x i = 0

def grade (n : ℤ) (x : Chain l r → R) (i : Chain l r) : R :=
  if rank i = n then x i else 0

theorem d_grade (n : ℤ) (x : Chain l r → R) :
    d R l r (grade R n x) = grade R (n-1) (d R l r x) := by
  funext i
  rw [d_apply,grade,d_apply,← Finset.sum_const_zero (s := (univ : Finset (Chain l r))),← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : coefficient i j = 0
  · simp [he]
  have h := (nonzero he).card
  have ht : rank j = n ↔ rank i = n - 1 := by unfold rank; omega
  simp only [grade,ht,mul_ite,mul_zero]

omit [Fintype D] in
theorem fixed_grade (n : ℤ) (x : Chain l r → R) :
    grade R n x = x ↔ Degree R rank n x := by
  constructor
  · intro h i hi
    conv_lhs => rw [← h]
    exact ite_eq_right hi
  intro h
  funext i
  by_cases he : rank i = n
  · exact ite_eq_left he
  exact (ite_eq_right he).trans (h _ he).symm

theorem d_degree {x : Chain l r → R} {n : ℤ} (hx : Degree R rank n x) :
    Degree R rank (n-1) (d R l r x) := by
  rw [← fixed_grade,← d_grade,(fixed_grade R _ _).mpr hx]

theorem identify {x y : Chain l r → R} (hi : High R a y)
    (he : ∀ i, a.Upper i → d R l r y i = x i) :
    homotopy R a x = y := by
  have h : lows R a (d R l r y - x) = 0 := by
    funext i
    exact sub_eq_zero.mpr (he i.val i.property)
  have hh := homotopy_zero R a h
  rw [map_sub,high_unique R a _ hi,sub_eq_zero] at hh
  exact hh.symm

theorem homotopy_grade (n : ℤ) (x : Chain l r → R) :
    homotopy R a (grade R n x) = grade R (n+1) (homotopy R a x) := by
  apply identify R a
  · intro i hi
    simp [grade,homotopy_high R a x i hi]
  intro i hi
  have he : d R l r (homotopy R a x) i = x i := congrFun (clear R a x) ⟨i,hi⟩
  rw [d_grade,add_sub_cancel_right,grade,grade,he]

theorem homotopy_degree {x : Chain l r → R} {n : ℤ} (hx : Degree R rank n x) :
    Degree R rank (n+1) (homotopy R a x) := by
  rw [← fixed_grade,← homotopy_grade,(fixed_grade R _ _).mpr hx]

theorem reduce_degree {x : Chain l r → R} {n : ℤ} (hx : Degree R rank n x) :
    Degree R rank n (reduce R l r a x) := by
  have h := d_degree R (homotopy_degree R a hx)
  have k := homotopy_degree R a (d_degree R hx)
  rw [add_sub_cancel_right] at h
  rw [sub_add_cancel] at k
  intro i hi
  rw [reduce_apply,Pi.sub_apply,Pi.sub_apply,hx i hi,h i hi,k i hi,sub_zero,sub_zero]

variable {a f} (b : Listing a f)
namespace Listing

omit [Fintype D] in
theorem place_degree {x : I → R} {n : ℤ} (hx : Degree R (rank ∘ f) n x) :
    Degree R rank n (place R f b.inj x) := by
  intro i hi
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    rw [place_at]
    exact hx j hi
  exact place_else _ _ _ _ h

theorem back_degree {x : I → R} {n : ℤ} (hx : Degree R (rank ∘ f) n x) :
    Degree R rank n (b.back R x) := reduce_degree R a (b.place_degree R hx)

theorem edge_degree {x : I → R} {n : ℤ} (hx : Degree R (rank ∘ f) n x) :
    Degree R (rank ∘ f) (n-1) (b.edge R x) :=
  fun i hi => d_degree R (b.place_degree R hx) (f i) hi

end Listing

end Flags.Integral

end LieVertices

end
end CommutingLifts
