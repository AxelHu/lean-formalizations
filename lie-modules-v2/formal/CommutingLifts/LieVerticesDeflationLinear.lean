module
public import CommutingLifts.LieVerticesDeflationFactor

/-!
# Every epimorphism of regular translation groups defines the quotient direction.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Relative Relative.Primal Flags.Flat
open scoped Relative.Affine Flags.Flat.Shift TensorProduct
namespace Deflation

variable {p : ℕ} [Fact p.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] [Finite V] [Finite W]
    {G T : Type} [Group G] [Group T] (R : Type) [CommRing R]

variable (s : Shift G V) (t : Shift T W) (φ : G →* T) (hφ : Function.Surjective φ)
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move)

def along (t : Shift T W) (φ : G →* T) : Shift G W :=
  ⟨fun g => t.move (φ g),fun g k => by rw [map_mul,t.add]⟩

def linear (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hs : Function.Bijective s.move) : V →ₗ[ZMod p] W :=
  let e := Equiv.ofBijective s.move hs
  let l := along t φ
  AddMonoidHom.toZModLinearMap p {
    toFun v := l.move (e.symm v)
    map_zero' := by
      rw [← s.one]
      change l.move (e.symm (e 1)) = _
      rw [e.symm_apply_apply,l.one]
    map_add' x y := by
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      have he : e u + e v = e (u*v) := (s.add _ _).symm
      rw [he,e.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply,l.add] }

omit [Finite V] [Finite W] in
theorem linear_apply (g : G) : linear s t φ p hs (s.move g) = t.move (φ g) := by
  let e := Equiv.ofBijective s.move hs
  exact congrArg (along t φ).move (e.symm_apply_apply g)

omit [Finite V] [Finite W] in
include hφ ht in
theorem linear_onto : Function.Surjective (linear s t φ p hs) := by
  intro w
  obtain ⟨y,rfl⟩ := ht.2 w
  obtain ⟨g,rfl⟩ := hφ y
  exact ⟨s.move g,linear_apply s t φ hs g⟩

def direction (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move) :
    φ.ker ≃ (linear s t φ p hs).ker := by
  let e := Equiv.ofBijective s.move hs
  refine e.subtypeEquiv (p := fun g => g ∈ φ.ker)
    (q := fun v => v ∈ (linear s t φ p hs).ker) ?_
  intro g
  change φ g = 1 ↔ linear s t φ p hs (s.move g) = 0
  rw [linear_apply,← t.one,ht.1.eq_iff]

end Deflation

end LieVertices

end
end CommutingLifts
