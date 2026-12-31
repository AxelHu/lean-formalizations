module
public import CommutingLifts.LieVerticesIntegralHomotopy

/-!
# The section of the cellular projection and its homotopy identities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral

variable {D : Type} [PartialOrder D] {l m r : D}

variable (R : Type) [CommRing R]
variable (a : Rule l r) [Fintype D]

variable {I : Type} (f : I → Chain l r)


structure Listing (a : Rule l r) (f : I → Chain l r) : Prop where
  inj : Function.Injective f
  covered : ∀ x, x ∈ Set.range f ↔ a.point x = none
  up : ClosedUp a

variable {a f} (b : Listing a f)
namespace Listing

def read (f : I → Chain l r) : (Chain l r → R) →ₗ[R] (I → R) :=
  LinearMap.funLeft R R f

def back : (I → R) →ₗ[R] (Chain l r → R) :=
  (reduce R l r a).comp (place R f b.inj)

def edge : Module.End R (I → R) :=
  (read R f).comp ((d R l r).comp (place R f b.inj))

theorem identity (x : I → R) : read R f (b.back R x) = x := by
  funext i
  change reduce R l r a (place R f b.inj x) (f i) = x i
  rw [reduce_cell R a b.up _ _ ((b.covered _).mp ⟨i,rfl⟩),place_at]

omit [Fintype D] in
theorem vanish (x : Chain l r → R) :
    Vanishes R a (x - place R f b.inj (read R f x)) := by
  intro j hj
  obtain ⟨i,rfl⟩ := (b.covered j).mpr hj
  rw [Pi.sub_apply,place_at]
  exact sub_self _

theorem reconstruct (x : Chain l r → R) :
    b.back R (read R f x) = reduce R l r a x := by
  have h := reduce_zero R a b.up (b.vanish R x)
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem read_edge (x : Chain l r → R) :
    read R f (d R l r x) = b.edge R (read R f x) := by
  have h := vanishes_d R a b.up (b.vanish R x)
  funext i
  have he := h (f i) ((b.covered _).mp ⟨i,rfl⟩)
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at he
  exact he

theorem back_edge (x : I → R) : d R l r (b.back R x) = b.back R (b.edge R x) := by
  have h := b.read_edge R (b.back R x)
  rw [b.identity R] at h
  rw [← h,b.reconstruct R,← reduce_boundary,← b.reconstruct R,b.identity R]

theorem square (x : I → R) : b.edge R (b.edge R x) = 0 := by
  have h := b.read_edge R (d R l r (b.back R x))
  rw [d_sq,map_zero,b.read_edge R,b.identity R] at h
  exact h.symm

theorem retract (x : Chain l r → R) :
    b.back R (read R f x) + (d R l r (homotopy R a x) + homotopy R a (d R l r x)) = x := by
  rw [reconstruct,reduce_apply,sub_sub,sub_add_cancel]

include b in
theorem read_homotopy (x : Chain l r → R) :
    read R f (homotopy R a x) = 0 := by
  funext i
  exact High.vanishes R a (homotopy_high R a x) (f i) ((b.covered _).mp ⟨i,rfl⟩)

theorem homotopy_back (x : I → R) : homotopy R a (b.back R x) = 0 :=
  homotopy_zero R a (reduce_low R a _)

theorem edge_matrix [Fintype I] (x : I → R) (i : I) :
    b.edge R x i = ∑ j, (coefficient (f i) (f j) : R) * x j := by
  change d R l r (place R f b.inj x) (f i) = _
  rw [d_apply]
  symm
  apply Fintype.sum_of_injective f b.inj
  · intro y hy
    rw [place_else _ _ _ _ hy,mul_zero]
  · intro j
    rw [place_at]

end Listing

end Flags.Integral

end LieVertices

end
end CommutingLifts
