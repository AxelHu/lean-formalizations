module

public import CommutingLifts.LieVerticesHigherSlots

/-!
# Inductive cancellation of every pair, including the end cases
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

def groups (ρ : Rep R G A) (n : ℕ) : Space R := box R (GroupH ρ n)

variable (ρ : Rep R G A) (p : R)

def integralTail (hc : C.Resolves) (hp : IsSMulRegular A p) :
    ∀ n, (prior C (scalar ρ p) n true).H ≃ₗ[R] Slot.Family (groups (reduced p ρ)) 2 n
  | 0 => (priorZero C ρ p).trans (Slot.low _ (by decide)).symm
  | 1 => (zeroOdd C p ρ hp).trans (Slot.low _ (by decide)).symm
  | n+2 => (splitOdd C ρ p n).trans
      ((LinearEquiv.prodCongr
        ((integralPair C p ρ hp n).trans (C.comparison hc n _))
        (integralTail hc hp n)).trans
          (Slot.separate (groups (reduced p ρ)) n (k := 2) (by decide)).symm)

def modularTail (hc : C.Resolves) :
    ∀ n, (prior C (scalar ρ 0) n true).H ≃ₗ[R] Slot.Family (groups ρ) 1 n
  | 0 => (priorZero C ρ 0).trans (Slot.low _ (by decide)).symm
  | 1 => ((fieldOdd C ρ).trans (C.comparison hc 0 ρ)).trans
      ((LinearEquiv.prodUnique (R := R) (M₂ := Empty → R)).symm.trans
        ((LinearEquiv.prodCongr (LinearEquiv.refl R _) (Slot.low _ (by decide)).symm).trans
          (Slot.separate (groups ρ) 0 (k := 1) (by decide)).symm))
  | n+2 => (splitOdd C ρ 0 n).trans
      ((LinearEquiv.prodCongr (zeroPair (C.adjacent ρ n)) (modularTail hc n)).trans
        ((LinearEquiv.prodAssoc R _ _ _).trans
          ((LinearEquiv.prodCongr (C.comparison hc (n+1) ρ)
            ((LinearEquiv.prodCongr (C.comparison hc n ρ) (LinearEquiv.refl R _)).trans
              (Slot.separate (groups ρ) n (k := 1) (by decide)).symm)).trans
            (Slot.separate (groups ρ) (n+1) (k := 1) (by decide)).symm)))

end Tensor

end
end CommutingLifts.LieVertices.Higher
