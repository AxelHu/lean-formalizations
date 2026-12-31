module
public import CommutingLifts.LieVerticesRelativeShears

/-!
# Affine flags, quotient flags and the join intertwiner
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

variable [Fintype (Space K V)]

abbrev affine (R : Type) [CommRing R] := relative R m.plane

abbrev smaller (R : Type) [CommRing R] (U : Submodule K V) := quotient R U m.plane

/-- A descending flag through the axis is a descending direction flag.
The lower forbidden space U plus the axis represents U in the quotient. -/
abbrev directions (R : Type) [CommRing R] (U : Submodule K V) :=
  St R (toDual m.axis) (toDual U ⊓ toDual m.axis)

def split (R : Type) [CommRing R] (h : U ≤ m.plane) :
    m.affine R ≃ₗ[R] top R (m.smaller R U) (⊤ : Space K V) (toDual U) :=
  join R R (show toDual m.plane ≤ toDual U from h) le_top

omit [Fintype (Space K V)] in
theorem trivial_below (h : U ≤ m.plane) (hd : D ≤ m.plane) (u : U)
    {x : Space K V} (hx : x ≤ toDual U) : ((m.action h hd).move u).perm x = x :=
  congrArg toDual (m.uniform h u (X := ofDual x) ((show U ≤ ofDual x from hx) u.property))

theorem lower_trivial (R : Type) [CommRing R] (h : U ≤ m.plane) (u : U)
    (g : m.smaller R U) :
    (((m.action h le_rfl).move u).lower
      (m.trivial_below h le_rfl u (x := toDual U) le_rfl)).pull R R g = g := by
  apply top_ext
  intro s hs
  change g.val (s.map ((m.action h le_rfl).move u).perm) = g.val s
  exact congrArg g.val (map_fixed fun _ hx => m.trivial_below h le_rfl u (hs.inside _ hx))

theorem split_action (R : Type) [CommRing R] (h : U ≤ m.plane) (u : U) (f : m.affine R) :
    m.split R h (((m.action h le_rfl).move u).pull R R f) =
    ((m.action h h).move u).pull R (m.smaller R U) (m.split R h f) := by
  have he := m.trivial_below h le_rfl u (x := toDual U) le_rfl
  unfold split
  rw [Motion.join_natural _ he]
  apply top_ext
  intro a _
  exact m.lower_trivial R h u _

variable [Fintype U]

theorem split_norm (R : Type) [CommRing R] (h : U ≤ m.plane) (f : m.affine R) :
    m.split R h ((m.action h le_rfl).norm R R f) =
    (m.action h h).norm R (m.smaller R U) (m.split R h f) := by
  rw [Translations.norm,Translations.norm,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun u _ => m.split_action R h u f

omit [Fintype U] in
theorem split_fixed (R : Type) [CommRing R] (h : U ≤ m.plane) (f : m.affine R) :
    f ∈ (m.action h le_rfl).fixed R R ↔
      m.split R h f ∈ (m.action h h).fixed R (m.smaller R U) := by
  rw [Translations.fixed_iff,Translations.fixed_iff]
  exact forall_congr' fun u => by rw [← m.split_action,(m.split R h).injective.eq_iff]

theorem split_image (R : Type) [CommRing R] (h : U ≤ m.plane) (f : m.affine R) :
    f ∈ LinearMap.range ((m.action h le_rfl).norm R R) ↔
      m.split R h f ∈ LinearMap.range ((m.action h h).norm R (m.smaller R U)) := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,(m.split_norm R h g).symm⟩
  · rintro ⟨g,hg⟩
    obtain ⟨v,rfl⟩ := (m.split R h).surjective g
    exact ⟨v,(m.split R h).injective ((m.split_norm R h v).trans hg)⟩

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
