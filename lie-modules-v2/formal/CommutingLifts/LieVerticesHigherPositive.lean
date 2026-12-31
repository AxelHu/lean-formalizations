module

public import CommutingLifts.LieVerticesHigherTail

/-!
# The integral and modular formulas in every positive degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

open Tensor

variable [Fintype B] [Fintype I] (C : Model R G) (s : B) (hs : Generates s)

/-- For i = n+1 the second factor has degrees n,n-2,... . -/
def positive (hp : IsSMulRegular A (Fintype.card B : R)) (n : ℕ) :
    GroupH (recursion χ ρ) (n+1) ≃ₗ[R]
      (I → GroupH ρ (n+1)) ×
        Slot.Family (groups (reduced (Fintype.card B : R) ρ)) 2 (n+2) := by
  let D := Standard.model R G
  let p : R := Fintype.card B
  let f := splitFibre χ ρ D s hs (Standard.resolves R G) n
  let e := integralPair D p ρ hp n
  let a := integralTail D ρ p (Standard.resolves R G) hp n
  let t := Slot.separate (groups (reduced p ρ)) n (k := 2) (by decide)
  exact f.trans ((LinearEquiv.prodCongr e
    (LinearEquiv.prodCongr (LinearEquiv.refl R (I → D.H ρ (n+1))) a)).trans
      ((LinearEquiv.prodAssoc R _ _ _).symm.trans
        ((LinearEquiv.prodCongr (LinearEquiv.prodComm R _ _) (LinearEquiv.refl R _)).trans
          ((LinearEquiv.prodAssoc R _ _ _).trans
            (LinearEquiv.prodCongr (LinearEquiv.refl R _) t.symm)))))

/-- For i = n+1 this is one copy per complement in degree i,
plus one copy in each lower degree from zero through n. -/
def positiveMod (hp : (Fintype.card B : R) = 0) (n : ℕ) :
    GroupH (recursion χ ρ) (n+1) ≃ₗ[R]
      (Option I → GroupH ρ (n+1)) × Slot.Family (groups ρ) 1 (n+1) := by
  let D := Standard.model R G
  let f := splitFibre χ ρ D s hs (Standard.resolves R G) n
  rw [hp] at f
  let a := modularTail D ρ (Standard.resolves R G) n
  let t := Slot.separate (groups ρ) n (k := 1) (by decide)
  let u := LinearEquiv.piOptionEquivProd R (M := fun _ : Option I => GroupH ρ (n+1))
  exact f.trans ((LinearEquiv.prodCongr (zeroPair (D.adjacent ρ n))
      (LinearEquiv.prodCongr (LinearEquiv.refl R (I → D.H ρ (n+1))) a)).trans
    ((LinearEquiv.prodProdProdComm R _ _ _ _).trans (LinearEquiv.prodCongr u.symm t.symm)))

end Line

end
end CommutingLifts.LieVertices.Higher
