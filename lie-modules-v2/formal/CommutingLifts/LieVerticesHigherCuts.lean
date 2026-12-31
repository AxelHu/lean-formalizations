module

public import CommutingLifts.LieVerticesHigherKernel

/-!
# Split off one row including the zero terms in negative degree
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

def cut : ∀ n : ℕ, Tot C n A ≃ₗ[R] (Row C n A × Tot C n.pred A)
  | 0 =>
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun x => (empty x).symm
      right_inv := fun x => Prod.ext (C.vacuous x.1).symm (empty x.2).symm
      map_add' := fun _ _ => (zero_add _).symm
      map_smul' := fun r _ => (smul_zero r).symm }
  | _+1 =>
    { toFun := fun x => (front x,back x)
      invFun := join
      left_inv := fun _ => Tensor.split rfl rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem cut_succ (n : ℕ) (x : Tot C (n+1) A) : cut C (n+1) x = (front x,back x) := rfl

def pack : ∀ n : ℕ, Row C n A →ₗ[R] Tot C n A
  | 0 => 0
  | _+1 => head

theorem cut_pack (n : ℕ) (x : Row C n A) : cut C n (pack C n x) = (x,0) := by
  cases n with
  | zero => rw [C.vacuous x]; rfl
  | succ n => rfl

variable {ρ : Rep R G A} (V : Vertical ρ)

def before : ∀ n : ℕ, Bool → Tot C n.pred A →ₗ[R] Tot C n A
  | 0, _ => 0
  | n+1, j => diff C V n j

theorem prior_square (n : ℕ) (j : Bool) (x : Tot C n.pred A) :
    diff C V n j (before C V n j x) = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact square C V n j x

def prior (n : ℕ) (j : Bool) : Window R :=
  ⟨box R (Tot C n.pred A),box R (Tot C n A),box R (Tot C (n+1) A),
    before C V n j,diff C V n j,prior_square C V n j⟩

def window (n : ℕ) (j : Bool) : Window R :=
  ⟨box R (Tot C n A),box R (Tot C (n+1) A),box R (Tot C (n+2) A),
    diff C V n j,diff C V (n+1) j,square C V n j⟩

theorem full_front (n : ℕ) (j : Bool) (x : Tot C n A) :
    front (diff C V n j x) = C.d ρ n (cut C n x).1 := by
  cases n with
  | zero => exact (map_zero _).symm
  | succ n => rfl

theorem full_back (n : ℕ) (j : Bool) (x : Tot C n A) :
    back (diff C V n j x) =
      pack C n (post (V.v j) (cut C n x).1) - before C V n (!j) (cut C n x).2 := by
  cases n with
  | zero => exact (empty _).trans (empty _).symm
  | succ n => rfl

end Tensor

end
end CommutingLifts.LieVertices.Higher
