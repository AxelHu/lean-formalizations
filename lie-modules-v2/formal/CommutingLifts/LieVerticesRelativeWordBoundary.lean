module
public import CommutingLifts.LieVerticesRelativeTopDegree

/-!
# Alternating deletion and the operation of prefixing a vertex
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

variable {P A R : Type} [AddCommGroup A] [CommRing R] [Module R A]


def prepend (x : P) (f : List P → A) : List P → A
  | [] => 0
  | y::a => if y = x then f a else 0

theorem prefix_column (x : P) (a : List P) (r : A) :
    prepend x (column a r) = column (x::a) r := by
  funext b
  cases b with
  | nil => simp [prepend,column]
  | cons y b =>
    by_cases h : y = x
    · simp [prepend,h,column]
    · simp [prepend,h,column]

variable [Fintype P]

theorem deletion_add (f g : List P → A) : deletion (f+g) = deletion f + deletion g := by
  funext a
  simp only [deletion,Pi.add_apply,sum_add_distrib,smul_add]

theorem deletion_zero : deletion (0 : List P → A) = 0 := by
  funext a
  simp [deletion]

theorem deletion_sub (f g : List P → A) : deletion (f-g) = deletion f - deletion g := by
  funext a
  simp only [deletion,Pi.sub_apply,sum_sub_distrib,smul_sub]

def boundary (R A P : Type) [CommRing R] [AddCommGroup A] [Module R A] [Fintype P] :
    (List P → A) →ₗ[R] (List P → A) where
  toFun := deletion
  map_add' := deletion_add
  map_smul' r f := by
    funext a
    change deletion (r • f) a = r • deletion f a
    simp only [deletion,Pi.smul_apply,← smul_sum]
    rw [smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem deletion_prefix (x : P) (f : List P → A) :
    deletion (prepend x f) = f - prepend x (deletion f) := by
  funext a
  cases a with
  | nil => simp [deletion_nil,prepend]
  | cons y a =>
    rw [deletion,sum_range_succ']
    by_cases h : y = x
    · subst y
      simp [prepend, List.take_succ_cons,List.drop_succ_cons,pow_succ,
        deletion,sub_eq_add_neg,add_comm]
    · simp [prepend,h,List.take_succ_cons,List.drop_succ_cons]

theorem square_column (a : List P) (r : A) :
    deletion (deletion (column a r)) = 0 := by
  induction a with
  | nil =>
    have h : deletion (column ([] : List P) r) = 0 := by
      funext s
      simp [deletion_column]
    rw [h,deletion_zero]
  | cons x a ih =>
    rw [← prefix_column,deletion_prefix,deletion_sub,deletion_prefix,ih]
    have h : prepend x (0 : List P → A) = 0 := by
      funext s
      cases s <;> simp [prepend]
    rw [h,sub_zero,sub_self]

end Simplicial

end
end CommutingLifts.LieVertices.Relative
