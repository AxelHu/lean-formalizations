module

public import CommutingLifts.LieVerticesHigherOdd

/-!
# Termwise reduction is cohomology with actual quotient coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

open Cohomology.Adjacent

abbrev Reduction (p : R) (A : Type) [AddCommGroup A] [Module R A] :=
  red p (box R A)

variable (p : R) (ρ : Rep R G A)

def quotientMap : A →ₗ[R] Reduction p A := (multiples p (box R A)).mkQ

theorem quotient_onto : Function.Surjective (quotientMap (A := A) p) :=
  Submodule.Quotient.mk_surjective _

def reduced : Rep R G (Reduction p A) where
  toFun g := reduce p (X := box R A) (Y := box R A) (ρ g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := quotient_onto p x
    change quotientMap p (A := A) (ρ 1 y) = quotientMap p (A := A) y
    rw [map_one,one_apply_eq_self]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := quotient_onto p x
    change quotientMap p (A := A) (ρ (g*h) y) = quotientMap p (A := A) (ρ g (ρ h y))
    rw [map_mul,mul_apply_eq_comp]

theorem quotient_move : Equivariant ρ (reduced p ρ) (quotientMap p) :=
  fun _ _ => rfl

theorem quotient_post_zero {J : Type} (x : J → A) :
    post (quotientMap p) x = 0 ↔ (multiples p (box R (J → A))).mkQ x = 0 := by
  rw [red_zero]
  constructor
  · intro hx
    choose v hv using fun i => (red_zero p (box R A) (x i)).mp (congrFun hx i)
    exact ⟨v,funext hv⟩
  rintro ⟨y,rfl⟩
  exact funext fun i => (red_zero p (box R A) _).mpr ⟨y i,rfl⟩

def onQuotient (J : Type) :
    Reduction p (J → A) →ₗ[R] (J → Reduction p A) :=
  (multiples p (box R (J → A))).liftQ (post (quotientMap p))
    (fun x hx => (quotient_post_zero p x).mpr (Submodule.Quotient.mk_eq_zero _ |>.mpr hx))

def splitQuotient (J : Type) :
    Reduction p (J → A) ≃ₗ[R] (J → Reduction p A) :=
  LinearEquiv.ofBijective (onQuotient p J) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨v,rfl⟩ := quotient_onto p x
      exact (quotient_post_zero p v).mp hx
    intro y
    obtain ⟨x,hx⟩ := post_onto (quotient_onto p) y
    exact ⟨quotientMap p (A := J → A) x,hx⟩)

theorem splitQuotient_apply {J : Type} (x : J → A) :
    splitQuotient p J (quotientMap p (A := J → A) x) = post (quotientMap p) x := rfl

end
end CommutingLifts.LieVertices.Higher
