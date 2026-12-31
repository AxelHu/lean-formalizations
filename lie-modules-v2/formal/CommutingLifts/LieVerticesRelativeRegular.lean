module
public import CommutingLifts.LieVerticesRelativeFixedAction

/-!
# Norm equals fixed module when the residue prime is regular in the coefficient ring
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

theorem regular (R : Type) [CommRing R]
    (hp : ∀ r : R, (Fintype.card K : R) * r = 0 → r = 0) (h : U ≤ m.plane) :
    m.image R h = m.invariants R h := by
  have hr (g : m.smaller R U) : Fintype.card K • g = 0 → g = 0 := by
    intro he
    apply Subtype.ext
    funext a
    have ht := congrArg (fun z : m.smaller R U => z.val a) he
    change Fintype.card K • g.val a = (0 : R) at ht
    rw [nsmul_eq_mul] at ht
    exact hp _ ht
  ext v
  rw [image,invariants,m.split_image R h,m.split_fixed R h,
    (m.fibres h).norm_eq_fixed m.cut (m.side h) Fintype.card_pos hr R]

end Origin
end Primal

open Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


theorem regular_fixed (hp : ∀ r : R, (p : R) * r = 0 → r = 0) (U : Submodule (ZMod p) V) :
    LinearMap.range (norm p R U) = fixed p R U := by
  let := Fintype.ofFinite (direction p U)
  exact (standard (ZMod p) V).regular R (by rwa [ZMod.card]) (into_plane p U)

theorem field_fixed (K : Type) [Field K] (hp : (p : K) ≠ 0) (U : Submodule (ZMod p) V) :
    LinearMap.range (norm p K U) = fixed p K U :=
  regular_fixed p K (fun _ h => (mul_eq_zero.mp h).resolve_left hp) U

end Affine

end
end CommutingLifts.LieVertices.Relative
