module
public import CommutingLifts.LieVerticesLadderLabels

/-!
# Transporting the affine labels to a double family without altering augmentation.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Higher.PrimeLine
open Flags.Flat
open scoped Flags.Flat.Shift
namespace Recurring

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]


namespace Axis
variable {U : Submodule (ZMod p) V} (a : Axis U)
variable {I : Type} (e : Option I ≃ Planes U)

abbrev Places (U : Submodule (ZMod p) V) := Σ H : Planes U, V ⧸ H.val

def positions : (Σ _ : Option I, B p) ≃ Places U :=
  Equiv.sigmaCongr e (fun i => a.address (e i))

variable (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]

def distribute : (Places U → A) ≃ₗ[R] Line.Families I (B p) A :=
  (LinearEquiv.funCongrLeft R A (a.positions e)).trans
    (LinearEquiv.piCurry R (fun (_ : Option I) (_ : B p) => A))

theorem distribute_apply (x : Places U → A) (i : Option I) (b : B p) :
    a.distribute e R A x i b = x ⟨e i,a.address (e i) b⟩ := rfl

theorem distribute_sum [Fintype I] [Fintype (Places U)] (x : Places U → A) :
    Line.aug R I (B p) A (a.distribute e R A x) = ∑ j, x j := by
  rw [← Equiv.sum_comp (a.positions e) x,Fintype.sum_sigma]
  rfl

abbrev others := {H : Planes U // H ≠ ⟨a.H,a.split⟩}

def index : Option a.others ≃ Planes U := Equiv.optionSubtypeNe (⟨a.H,a.split⟩ : Planes U)

end Axis
end Recurring

end LieVertices

end
end CommutingLifts
