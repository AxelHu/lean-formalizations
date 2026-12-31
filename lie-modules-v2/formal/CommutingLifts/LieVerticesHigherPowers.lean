module

public import CommutingLifts.LieVerticesHigherCoefficients

/-!
# Finite multiplicities of two kinds of elementary divisors
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Powers

variable (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]

def plus (m n : ℕ) :
    ((Fin m → A) × (Fin n → A)) ≃ₗ[R] (Fin (m+n) → A) :=
  let s : ((Fin m → A) × (Fin n → A)) ≃ₗ[R] ((Fin m ⊕ Fin n) → A) :=
    { toFun := fun x => Sum.elim x.1 x.2
      invFun := fun v => (fun i => v (Sum.inl i),fun j => v (Sum.inr j))
      left_inv := fun _ => rfl
      right_inv := by intro v; funext i; cases i <;> rfl
      map_add' := by intro x y; funext i; cases i <;> rfl
      map_smul' := by intro r x; funext i; cases i <;> rfl }
  s.trans (LinearEquiv.funCongrLeft R A finSumFinEquiv.symm)

def times (I : Type) [Fintype I] (n : ℕ) :
    (I → Fin n → A) ≃ₗ[R] (Fin (Fintype.card I*n) → A) :=
  let s : (I → Fin n → A) ≃ₗ[R] (I × Fin n → A) :=
    { toFun := flat R
      invFun := nest R
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := map_add _
      map_smul' := map_smul _ }
  s.trans (LinearEquiv.funCongrLeft R A (Fintype.equivOfCardEq (by simp)))

variable {R A}

def distribute (I : Type) {A M : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] :
    (I → A × M) ≃ₗ[R] (I → A) × (I → M) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Blocks (p q : R) (m n : ℕ) :=
  (Fin m → Reduction p R) × (Fin n → Reduction q R)

variable (p q : R)

def combine (a b c d : ℕ) :
    (Blocks p q a b × Blocks p q c d) ≃ₗ[R] Blocks p q (a+c) (b+d) :=
  (LinearEquiv.prodProdProdComm R _ _ _ _).trans
    (LinearEquiv.prodCongr (plus R _ a c) (plus R _ b d))

def copies (I : Type) [Fintype I] (a b : ℕ) : (I → Blocks p q a b) ≃ₗ[R]
    Blocks p q (Fintype.card I*a) (Fintype.card I*b) :=
  (distribute I).trans (LinearEquiv.prodCongr (times R _ I a) (times R _ I b))

def adjust {a b c d : ℕ} (h : a = c) (k : b = d) :
    Blocks p q a b ≃ₗ[R] Blocks p q c d := by
  subst c d
  exact LinearEquiv.refl _ _

def none : Blocks p q 0 0 ≃ₗ[R] (Empty → R) :=
  LinearEquiv.ofSubsingleton _ _

def oneFirst : Blocks p q 1 0 ≃ₗ[R] Reduction p R :=
  LinearEquiv.prodUnique.trans (LinearEquiv.funUnique _ _ _)

def oneSecond : Blocks p q 0 1 ≃ₗ[R] Reduction q R :=
  LinearEquiv.uniqueProd.trans (LinearEquiv.funUnique _ _ _)

end Powers

end
end CommutingLifts.LieVertices.Higher
