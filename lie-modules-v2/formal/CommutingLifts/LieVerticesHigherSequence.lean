module

public import CommutingLifts.LieVerticesHigherDerived

/-!
# Derived recurrence from a short exact sequence of representations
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

variable [Fintype B] [Fintype I]
    {L : Type} [AddCommGroup L] [Module R L] (κ : Rep R (G × B) L)

/-- The exact sequence at coefficient level. The last arrow is
the actual sum of augmentations and is onto by `aug_onto`. -/
structure Sequence where
  i : L →ₗ[R] Families I B A
  equivariant : Equivariant κ (middle χ ρ) i
  injective : Function.Injective i
  exact : ∀ y, aug R I B A y = 0 ↔ ∃ x, i x = y

def actual : Sequence χ ρ (recursion χ ρ) where
  i := (kerAug R I B A).subtype
  equivariant := recursive_move χ ρ
  injective := Subtype.val_injective
  exact y := ⟨fun h => ⟨⟨y,h⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.property⟩

namespace Sequence

variable {χ ρ κ} (q : Sequence χ ρ κ)

def equiv : L ≃ₗ[R] kerAug R I B A :=
  LinearEquiv.ofBijective
    (q.i.codRestrict _ fun x => (q.exact _).mpr ⟨x,rfl⟩)
    ⟨fun _ _ h => q.injective (congrArg Subtype.val h),by
      intro y
      obtain ⟨x,hx⟩ := (q.exact y.val).mp y.property
      exact ⟨x,Subtype.ext hx⟩⟩

theorem move : Equivariant κ (recursion χ ρ) q.equiv.toLinearMap :=
  fun g x => Subtype.ext (q.equivariant g x)

def group (n : ℕ) : GroupH κ n ≃ₗ[R] GroupH (recursion χ ρ) n :=
  groupIso q.equiv q.move n

variable (s : B) (hs : Generates s)

def derived (hp : IsSMulRegular A (Fintype.card B : R)) (n : ℕ) :
    GroupH κ n ≃ₗ[R] (I → GroupH ρ n) ×
      Slot.Family (groups (reduced (Fintype.card B : R) ρ)) 2 (n+1) :=
  (q.group n).trans (Line.derived χ ρ s hs hp n)

def derivedMod (hp : (Fintype.card B : R) = 0) (n : ℕ) :
    GroupH κ n ≃ₗ[R] (Option I → GroupH ρ n) × Slot.Family (groups ρ) 1 n :=
  (q.group n).trans (Line.derivedMod χ ρ s hs hp n)

end Sequence
end Line

end
end CommutingLifts.LieVertices.Higher
