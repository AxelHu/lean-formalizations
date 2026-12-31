module
public import CommutingLifts.LieVerticesRelativeTruncation

/-!
# Expansion of truncated cycles in any finite coordinate system
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {R A B I : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]


def shortMap (E Y : P) (e : A →ₗ[R] B) :
    truncated R A E Y →ₗ[R] truncated R B E Y where
  toFun f := ⟨fun a => e (f.val a),by
    have hf : ShortCycle E Y f.val := f.property
    constructor
    · exact fun _ hn => hf.support (fun h => hn (by simp [h]))
    · intro a b
      rw [← map_sum,hf.panel,map_zero]⟩
  map_add' f g := Subtype.ext (funext fun a => map_add e (f.val a) (g.val a))
  map_smul' r f := Subtype.ext (funext fun a => map_smul e r (f.val a))

def shortCoeffs (E Y : P) (e : A ≃ₗ[R] B) :
    truncated R A E Y ≃ₗ[R] truncated R B E Y :=
  { shortMap E Y e.toLinearMap with
    invFun := shortMap E Y e.symm.toLinearMap
    left_inv := fun f => Subtype.ext (funext fun a => e.symm_apply_apply (f.val a))
    right_inv := fun g => Subtype.ext (funext fun a => e.apply_symm_apply (g.val a)) }

theorem shortCoeffs_at (E Y : P) (e : A ≃ₗ[R] B) (f : truncated R A E Y) (s : List P) :
    (shortCoeffs E Y e f).val s = e (f.val s) := rfl

def shortCoordinates (E Y : P) (e : A ≃ₗ[R] (I → R)) :
    truncated R A E Y ≃ₗ[R] (I → truncated R R E Y) where
  toFun f i := shortMap E Y ((LinearMap.proj i).comp e.toLinearMap) f
  invFun g := ⟨fun a => e.symm (fun i => (g i).val a),by
    have hg (i : I) : ShortCycle E Y (g i).val := (g i).property
    constructor
    · intro a hn
      by_contra h
      have hz : (fun i => (g i).val a) = 0 :=
        funext fun i => Classical.byContradiction fun hh => h ((hg i).support hh)
      exact hn (by rw [hz,map_zero])
    · intro a b
      rw [← map_sum,LinearEquiv.map_eq_zero_iff]
      funext i
      rw [Finset.sum_apply (M := fun _ : I => R) i univ (fun x j => (g j).val (a ++ x :: b))]
      exact (hg i).panel a b⟩
  left_inv f := Subtype.ext (funext fun a => e.symm_apply_apply (f.val a))
  right_inv g := funext fun i => Subtype.ext (funext fun a =>
    congrFun (e.apply_symm_apply fun j => (g j).val a) i)
  map_add' f g := funext fun _ => map_add _ f g
  map_smul' r f := funext fun _ => map_smul _ r f

theorem shortCoordinates_at (E Y : P) (e : A ≃ₗ[R] (I → R))
    (f : truncated R A E Y) (i : I) (s : List P) :
    (shortCoordinates E Y e f i).val s = e (f.val s) i := rfl

end
end CommutingLifts.LieVertices.Relative
