module

public import CommutingLifts.LieVerticesHigherSequence
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A split onto cycles from the projectivity of the boundary module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R : Type} [CommRing R]

namespace UCT

variable (D : Adjacent R) (p : R)

/-- No splitting of the cohomology sequence is assumed here. -/
structure Projection where
  f : D.M →ₗ[R] D.low.cycles
  fixed : ∀ x : D.low.cycles, f x.val = x

def project [Projective R D.b.range] : Projection D := by
  have hs : Function.Surjective D.b.rangeRestrict := by
    intro x
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y,Subtype.ext hy⟩
  let t := (D.b.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)).choose
  have ht : D.b.rangeRestrict.comp t = LinearMap.id :=
    (D.b.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hs)).choose_spec
  let k := LinearMap.id - t.comp D.b.rangeRestrict
  refine ⟨k.codRestrict _ ?_,?_⟩
  · intro x
    change D.b (x - t (D.b.rangeRestrict x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr
      (congrArg Subtype.val (LinearMap.congr_fun ht (D.b.rangeRestrict x))).symm
  intro x
  apply Subtype.ext
  change x.val - t (D.b.rangeRestrict x.val) = x.val
  rw [show D.b.rangeRestrict x.val = 0 from Subtype.ext x.property,map_zero,sub_zero]

abbrev Fibre := (D.scalar p).fibre
abbrev Torsion := LinearMap.ker (p • (LinearMap.id : D.high.H →ₗ[R] D.high.H))

def high : (Fibre D p).cycles →ₗ[R] D.high.cycles where
  toFun x := ⟨x.val.1,((D.scalar_cycle p _ _).mp x.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def upper : (Fibre D p).cycles →ₗ[R] Torsion D p :=
  (D.high.proj.comp (high D p)).codRestrict _ fun x => by
    change p • D.high.proj (high D p x) = 0
    rw [← map_smul,D.high.exact_iff]
    exact ⟨x.val.2,((D.scalar_cycle p _ _).mp x.property).2.symm⟩

variable (e : Projection D)

def lower : (Fibre D p).cycles →ₗ[R] Reduction p D.low.H where
  toFun x := quotientMap p (A := D.low.H) (D.low.proj (e.f x.val.2))
  map_add' x y := by
    change quotientMap p (A := D.low.H) (D.low.proj (e.f (x.val.2 + y.val.2))) = _
    rw [map_add,map_add,map_add]
  map_smul' r x := by
    change quotientMap p (A := D.low.H) (D.low.proj (e.f (r • x.val.2))) = _
    rw [map_smul,map_smul,map_smul]
    rfl

abbrev read := (lower D p e).prod (upper D p)

end UCT

end
end CommutingLifts.LieVertices.Higher
