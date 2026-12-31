module

public import CommutingLifts.LieVerticesHigherQuotient

/-!
# The scalar-pair calculation gives reduced group cohomology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

open Cohomology.Adjacent

variable (C : Model R G) (p : R) (ρ : Rep R G A)

theorem splitQuotient_d (n : ℕ) (x : Reduction p (C.idx n → A)) :
    splitQuotient p (C.idx (n+1))
      (reduce p (X := box R (C.idx n → A)) (Y := box R (C.idx (n+1) → A)) (C.d ρ n) x) =
        C.d (reduced p ρ) n (splitQuotient p (C.idx n) x) := by
  obtain ⟨v,rfl⟩ := quotient_onto p x
  exact (C.natural _ _ _ (quotient_move p ρ) n v).symm

def reducedWindow (n : ℕ) :
    ((C.adjacent ρ n).modWindow p).H ≃ₗ[R] C.H (reduced p ρ) n :=
  windowIso (X := (C.adjacent ρ n).modWindow p) (Y := C.window (reduced p ρ) n)
    (splitQuotient p (C.idx n)) (splitQuotient p (C.idx (n+1))) (splitQuotient p (C.idx (n+2)))
    (splitQuotient_d C p ρ n) (splitQuotient_d C p ρ (n+1))

theorem pointwise_regular (I : Type) (h : IsSMulRegular A p) :
    IsSMulRegular (I → A) p :=
  fun _ _ he => funext fun i => h (congrFun he i)

def integralPair (h : IsSMulRegular A p) (n : ℕ) :
    ((C.adjacent ρ n).scalar p).fibre.H ≃ₗ[R] C.H (reduced p ρ) n :=
  ((C.adjacent ρ n).pairIso p (pointwise_regular p _ h) (pointwise_regular p _ h)).trans
    (reducedWindow C p ρ n)

end
end CommutingLifts.LieVertices.Higher
