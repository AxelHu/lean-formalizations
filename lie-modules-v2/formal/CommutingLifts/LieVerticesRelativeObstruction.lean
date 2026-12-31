module
public import CommutingLifts.LieVerticesRelativeSubquotient

/-!
# The quotient of modular invariants by norms
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

open Translations


namespace Translations

variable {D : P} {G : Type} [AddCommGroup G] [Fintype G] {p : ℕ} {m : Translations G E D}

def Fibres.obstruction (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (hp : 0 < p) (hz : ∀ v : A, p • v = 0) :
    Subquotient (A := ↥(top R A E D)) (m.fixed R A) (LinearMap.range (m.norm R A)) ≃ₗ[R] truncated R A H (D ⊓ H) :=
  quotientOnto (A := ↥(top R A E D)) (B := ↥(truncated R A H (D ⊓ H)))
    (m.fixed R A) (LinearMap.range (m.norm R A))
    ((terminal R A H (D ⊓ H)).comp (L.fixedModular h hd R A hz).toLinearMap)
    (fun v => (L.modular_image h hd hp hz v).trans (terminal_zero _).symm)
    ((terminal_surjective R A inf_le_right).comp (L.fixedModular h hd R A hz).surjective)

theorem Fibres.obstruction_at (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    {R : Type} [CommRing R] [Module R A] (hp : 0 < p) (hz : ∀ v : A, p • v = 0)
    (f : m.fixed R A) (a : List P) :
    (L.obstruction h hd R A hp hz (Submodule.Quotient.mk f)).val a =
      lastFace (portion H f.val.val) a := by
  rw [Fibres.obstruction,quotientOnto_apply]
  rfl

end Translations

end
end CommutingLifts.LieVertices.Relative
