module
public import CommutingLifts.LieVerticesDeflationFixed
public import CommutingLifts.LieVerticesLadderModular

/-!
# The restriction of an elementary affine factor has the predicted multiplicity for every quotient.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Higher
open Flags.Flat.Shift
namespace Deflation

variable {G T : Type} [Group G] [Group T] {p : ℕ} [Fact p.Prime] (φ : G →* T)
    (hφ : Function.Surjective φ)

omit [Fact p.Prime] in
include hφ in
theorem push (h : Source.Elementary G p) : Source.Elementary T p where
  comm x y := by
    obtain ⟨u,rfl⟩ := hφ x
    obtain ⟨v,rfl⟩ := hφ y
    rw [← map_mul,← map_mul,h.comm]
  exponent x := by
    obtain ⟨u,rfl⟩ := hφ x
    rw [← map_pow,h.exponent,map_one]

omit [Fact p.Prime] in
theorem image {V : Subgroup G} (h : Source.Elementary V p) :
    Source.Elementary (V.map φ) p :=
  push (φ.subgroupMap V) (φ.subgroupMap_surjective V) h

variable [Fintype G] [Fintype T]

def between {R : Type} [CommRing R] (hp : ∀ x : R, (p : R)*x = 0 → x = 0)
    (h : Source.Elementary G p) (b : Source.Elementary T p) :
    Components (A := ↥(IndFixed.invariants (h.translation R) φ))
      (N := fun _ : Fin (amount p (height p G) (height p T)) => b.lattice R)
      (IndFixed.deflate (h.translation R) φ hφ)
      (fun _ => b.translation R) := by
  let := h.abelian
  let := h.vector
  let := b.abelian
  let := b.vector
  rw [← h.action.shift_rank (p := p) h.regular,← b.action.shift_rank (p := p) b.regular]
  exact factors R h.action b.action φ hφ h.regular b.regular hp

def actual (h : Source.Elementary G p) :
    Components (A := ↥(IndFixed.invariants (h.translation (Zp p)) φ))
      (N := fun _ : Fin (amount p (height p G) (height p T)) =>
        (push φ hφ h).lattice (Zp p))
      (IndFixed.deflate (h.translation (Zp p)) φ hφ)
      (fun _ => (push φ hφ h).translation (Zp p)) := by
  let := zp_charZero p
  exact between φ hφ (fun x hx => (mul_eq_zero.mp hx).resolve_left
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) h _

end Deflation

end LieVertices

end
end CommutingLifts
