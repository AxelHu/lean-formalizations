module
public import CommutingLifts.LieVerticesRelativeRelabel

/-!
# Literal factors of the affine join and of its invariant lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


open scoped TensorProduct

omit [Finite V] in
theorem snd_onto : Function.Surjective (LinearMap.snd (ZMod p) (ZMod p) V) :=
  fun v => ⟨(0,v),rfl⟩

omit [Finite V] in
theorem snd_axis : LinearMap.ker (LinearMap.snd (ZMod p) (ZMod p) V) =
    (standard (ZMod p) V).axis := by
  ext x
  rw [LinearMap.mem_ker,Origin.axis,Submodule.mem_span_singleton]
  change x.2 = 0 ↔ ∃ a : ZMod p, (a • (1 : ZMod p),a • (0 : V)) = x
  constructor
  · exact fun h => ⟨x.1,Prod.ext (by simp) (by simp [h])⟩
  · rintro ⟨a,ha⟩
    simpa using (congrArg Prod.snd ha).symm

omit [Finite V] in
theorem snd_direction (U : Submodule (ZMod p) V) :
    U.comap (LinearMap.snd (ZMod p) (ZMod p) V) = direction p U ⊔ (standard (ZMod p) V).axis := by
  rw [← snd_axis]
  ext x
  change x.2 ∈ U ↔ _
  constructor
  · intro hx
    exact Submodule.mem_sup.mpr ⟨(0,x.2),(mem_direction p U _).mpr ⟨rfl,hx⟩,(x.1,0),
      LinearMap.mem_ker.mpr rfl,Prod.ext (zero_add _) (add_zero _)⟩
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    change a.2 + b.2 ∈ U
    rw [show b.2 = 0 from LinearMap.mem_ker.mp hb,add_zero]
    exact ((mem_direction p U _).mp ha).2

def linearFactor (U : Submodule (ZMod p) V) :
    (standard (ZMod p) V).directions R (direction p U) ≃ₗ[R] relative R U :=
  descend R (snd_onto p) (snd_axis p) (snd_direction p U)

def affineJoin (U : Submodule (ZMod p) V) :
    M p R V ≃ₗ[R] M p R (V ⧸ U) ⊗[R] relative R (direction p U) :=
  (joinPrimal R (into_plane p U)).trans
    (TensorProduct.congr (projection p R U) (LinearEquiv.refl R _))

def factorsOnly (U : Submodule (ZMod p) V) :
    ((standard (ZMod p) V).smaller R (direction p U) ⊗[R]
      (standard (ZMod p) V).directions R (direction p U)) ≃ₗ[R]
    M p R (V ⧸ U) ⊗[R] relative R U :=
  TensorProduct.congr (projection p R U) (linearFactor p R U)

end Affine

end
end CommutingLifts.LieVertices.Relative
