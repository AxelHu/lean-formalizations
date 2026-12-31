module
public import CommutingLifts.LieVerticesAffineModule
public import CommutingLifts.LieVerticesGridAffineIndex
public import Mathlib.Algebra.Module.ZMod

/-!
# Affine permutations on a free block act on the actual lattice of flats.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Equiv Flags
namespace Green

namespace Flats
variable {E H : Type} [CommGroup E] [Group H] (α : H →* Perm E)
    (β : H →* MulAut E) {p : ℕ} [Fact p.Prime] [Module (ZMod p) (Additive E)]

local notation "V" => Additive E
local notation "A" => AffineSubspace (ZMod p) (Additive E)

def linearPart (p : ℕ) [Module (ZMod p) (Additive E)] (γ : MulAut E) :
    V →ₗ[ZMod p] V :=
  (show V →+ V from
    { toFun := fun x => Additive.ofMul (γ x.toMul)
      map_zero' := congrArg Additive.ofMul (map_one γ)
      map_add' x y := congrArg Additive.ofMul (map_mul γ x.toMul y.toMul) }).toZModLinearMap p

def formula (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive E)] (g : H) :
    V →ᵃ[ZMod p] V :=
  (AffineEquiv.constVAdd (ZMod p) V (Additive.ofMul (α g 1))).toAffineMap.comp
    (linearPart p (β g)).toAffineMap

variable (hx : ∀ g x, α g x = β g x * α g 1)

include hx in
theorem atPoint (g : H) (x : V) :
    formula α β p g x = Additive.ofMul (α g x.toMul) := by
  change Additive.ofMul (α g 1 * β g x.toMul) = _
  rw [mul_comm,← hx]

include hx in
theorem member (g : H) (x : V) (U : A) :
    x ∈ U.map (formula α β p g) ↔ Additive.ofMul (α g⁻¹ x.toMul) ∈ U := by
  rw [AffineSubspace.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa [atPoint α β hx] using hz
  · intro h
    refine ⟨_,h,?_⟩
    simp [atPoint α β hx]

def order (hx : ∀ g x, α g x = β g x * α g 1) (g : H) : A ≃o A where
  toFun U := U.map (formula α β p g)
  invFun U := U.map (formula α β p g⁻¹)
  left_inv U := AffineSubspace.ext fun x => by simp [member α β hx]
  right_inv U := AffineSubspace.ext fun x => by simp [member α β hx]
  map_rel_iff' := by
    intro U D
    refine ⟨fun h x h' => ?_,AffineSubspace.map_mono _⟩
    have hv := h (show Additive.ofMul (α g x.toMul) ∈ U.map (formula α β p g) from
      by simpa [member α β hx] using h')
    simpa [member α β hx] using hv

@[instance_reducible] def symmetry (hx : ∀ g x, α g x = β g x * α g 1) :
    Symmetry H A where
  relabel := order α β hx
  identity U := AffineSubspace.ext fun y => by
    change y ∈ U.map (formula α β p 1) ↔ _
    simp [member α β hx]
  product g h U := AffineSubspace.ext fun y => by
    change y ∈ U.map (formula α β p (g*h)) ↔
      y ∈ (U.map (formula α β p h)).map (formula α β p g)
    simp [member α β hx]

open scoped Symmetry
open Flat.Shift

theorem translation (hx : ∀ g x, α g x = β g x * α g 1)
    (g : H) (u : E) (hgu : ∀ x, α g x = u*x) (U : A) :
    (order α β hx g) U = translate (ZMod p) (Additive.ofMul u) U := by
  apply AffineSubspace.ext
  intro x
  change x ∈ U.map (formula α β p g) ↔ _
  rw [translate,AffineSubspace.mem_map,AffineSubspace.mem_map]
  simp only [atPoint α β hx,hgu]
  rfl

end Flats
end Green

end LieVertices

end
end CommutingLifts
