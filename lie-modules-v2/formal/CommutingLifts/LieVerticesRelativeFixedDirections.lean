module
public import CommutingLifts.LieVerticesRelativeInvariants
public import CommutingLifts.LieVerticesRelativeCone

/-!
# Reading modular invariants as direction coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]

variable [Fintype (Space K V)] [Fintype U] [Fintype K]


open Translations

omit [Fintype K] [Fintype U] in
def splitFixed (R : Type) [CommRing R] (h : U ≤ m.plane) :
    m.invariants R h ≃ₗ[R] (m.action h h).fixed R (m.smaller R U) :=
  (m.split R h).ofSubmodules _ _ (by
    ext y
    obtain ⟨f,rfl⟩ := (m.split R h).surjective y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨g,hg,he⟩
      have he' := (m.split R h).injective he
      exact (m.split_fixed R h f).mp (he' ▸ hg)
    · intro hf
      exact ⟨f,(m.split_fixed R h f).mpr hf,rfl⟩)

omit [Fintype U] in
theorem kills_smaller (R : Type) [CommRing R] (hp : (Fintype.card K : R) = 0)
    (f : m.smaller R U) : Fintype.card K • f = 0 := by
  rw [← Nat.cast_smul_eq_nsmul R,hp,zero_smul]

def fixedDirections (R : Type) [CommRing R] (hp : (Fintype.card K : R) = 0)
    (h : U ≤ m.plane) :
    m.invariants R h ≃ₗ[R] partialTop R (m.smaller R U) (toDual m.axis) (toDual U ⊓ toDual m.axis) :=
  (m.splitFixed R h).trans ((m.fibres h).fixedModular m.cut (m.side h)
    R (m.smaller R U) (m.kills_smaller R hp))

theorem fixed_image {R : Type} [CommRing R] (hp : (Fintype.card K : R) = 0)
    (h : U ≤ m.plane) (f : m.invariants R h) :
    f.val ∈ m.image R h ↔
      terminal R (m.smaller R U) (toDual m.axis) (toDual U ⊓ toDual m.axis)
        (m.fixedDirections R hp h f) = 0 := by
  rw [terminal_zero]
  exact (m.split_image R h f.val).trans
    ((m.fibres h).modular_image m.cut (m.side h) Fintype.card_pos
      (m.kills_smaller R hp) (m.splitFixed R h f))

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
