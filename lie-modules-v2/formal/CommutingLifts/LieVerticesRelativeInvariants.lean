module
public import CommutingLifts.LieVerticesRelativeAffineJoin

/-!
# The actual translation norm, integral fixed space, and tensor factors
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open scoped TensorProduct
open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]

variable [Fintype (Space K V)] [Fintype U] [Fintype K]

abbrev image (R : Type) [CommRing R] (h : U ≤ m.plane) :=
  LinearMap.range ((m.action h le_rfl).norm R R)

abbrev invariants (R : Type) [CommRing R] (h : U ≤ m.plane) :=
  (m.action h le_rfl).fixed R R

theorem integral (h : U ≤ m.plane) : m.image ℤ h = m.invariants ℤ h := by
  have hp : 0 < Fintype.card K := Fintype.card_pos
  have hr (g : m.smaller ℤ U) : Fintype.card K • g = 0 → g = 0 := by
    intro he
    apply Subtype.ext
    funext a
    have ht := congrArg (fun z : m.smaller ℤ U => z.val a) he
    change Fintype.card K • g.val a = (0 : ℤ) at ht
    rw [nsmul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hp.ne')
  ext v
  rw [image,invariants,m.split_image ℤ h,m.split_fixed ℤ h,
    (m.fibres h).norm_eq_fixed m.cut (m.side h) hp hr ℤ]

omit [Fintype K] in
def splitRange (R : Type) [CommRing R] (h : U ≤ m.plane) :
    m.image R h ≃ₗ[R] LinearMap.range ((m.action h h).norm R (m.smaller R U)) :=
  (m.split R h).ofSubmodules _ _ (by
    ext y
    obtain ⟨f,rfl⟩ := (m.split R h).surjective y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨g,hg,he⟩
      have he' := (m.split R h).injective he
      exact (m.split_image R h f).mp (he' ▸ hg)
    · intro hf
      exact ⟨f,(m.split_image R h f).mpr hf,rfl⟩)

def directionsRead (R : Type) [CommRing R] (h : U ≤ m.plane) :
    m.image R h ≃ₗ[R] top R (m.smaller R U) (toDual m.axis) (toDual U ⊓ toDual m.axis) :=
  (m.splitRange R h).trans ((m.fibres h).imageEquiv m.cut (m.side h)
    Fintype.card_pos R (m.smaller R U))

def invariantTensor (R : Type) [CommRing R] (h : U ≤ m.plane) :
    m.image R h ≃ₗ[R] m.smaller R U ⊗[R] m.directions R U :=
  (m.directionsRead R h).trans (tensor R (m.smaller R U) inf_le_right).symm

theorem directionsRead_formula {R : Type} [CommRing R] (h : U ≤ m.plane)
    (f : m.image R h) (a : List (Space K V)) (ha : Inside (toDual m.axis) a) :
    (m.directionsRead R h f).val a = (m.split R h f.val).val a :=
  ite_eq_left ha

theorem direction_coeff {R : Type} [CommRing R] (h : U ≤ m.plane)
    (f : m.image R h) {a b : List (Space K V)}
    (ha : Chamber (toDual m.axis) (toDual U ⊓ toDual m.axis) a)
    (hb : Chamber (toDual U) (toDual m.plane) b) :
    ((m.directionsRead R h f).val a).val b = f.val.val (a ++ raiseBy (finish ⊥ a) b) := by
  have hv := (m.cut.chamber_slice (m.side h) ha.inside).mpr ha
  rw [m.directionsRead_formula h f a ha.inside]
  exact join_apply (show toDual m.plane ≤ toDual U from h) le_top f.val hv hb

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
