module

public import CommutingLifts.LieVerticesHigherComparison

/-!
# The finite rows in a fixed total degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Tensor

variable (C : Model R G)

def rows : ℕ → Type
  | 0 => Empty
  | n+1 => C.idx (n+1) ⊕ rows n

abbrev Row (n : ℕ) (A : Type) := C.idx n → A
abbrev Tot (n : ℕ) (A : Type) := rows C n → A

variable {C}

def front {n : ℕ} : Tot C (n+1) A →ₗ[R] Row C (n+1) A where
  toFun x i := x (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def back {n : ℕ} : Tot C (n+1) A →ₗ[R] Tot C n A where
  toFun x j := x (Sum.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def join {n : ℕ} : (Row C (n+1) A × Tot C n A) →ₗ[R] Tot C (n+1) A where
  toFun x := Sum.elim x.1 x.2
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

def head {n : ℕ} : Row C (n+1) A →ₗ[R] Tot C (n+1) A :=
  join.comp (LinearMap.id.prod 0)

@[simp] theorem front_join {n : ℕ} (x : Row C (n+1) A) (y : Tot C n A) :
    front (join (x,y)) = x := rfl

@[simp] theorem back_join {n : ℕ} (x : Row C (n+1) A) (y : Tot C n A) :
    back (join (x,y)) = y := rfl

@[simp] theorem front_head {n : ℕ} (x : Row C (n+1) A) : front (head x) = x := rfl

@[simp] theorem back_head {n : ℕ} (x : Row C (n+1) A) : back (head x) = 0 := rfl

theorem split {n : ℕ} {x y : Tot C (n+1) A} (h : front x = front y)
    (k : back x = back y) : x = y := by
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr j => exact congrFun k j

omit [Module R A] in
theorem empty (x : Tot C 0 A) : x = 0 := funext fun i => nomatch i

theorem head_of_back {n : ℕ} {x : Tot C (n+1) A} (h : back x = 0) :
    head (front x) = x := split rfl h.symm

@[simp] theorem front_post {n : ℕ} (f : A →ₗ[R] M) (x : Tot C (n+1) A) :
    front (post f x) = post f (front x) := rfl

@[simp] theorem back_post {n : ℕ} (f : A →ₗ[R] M) (x : Tot C (n+1) A) :
    back (post f x) = post f (back x) := rfl

end Tensor

end
end CommutingLifts.LieVertices.Higher
