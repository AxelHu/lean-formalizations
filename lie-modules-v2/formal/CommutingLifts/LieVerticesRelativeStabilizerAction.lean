module
public import CommutingLifts.LieVerticesRelativeAffineAction

/-!
# The norm and fixed lattice formulas for every affine symmetry of the direction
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

namespace Change

variable {m : Origin K V} {U : Submodule K V} (g : m.Change U)
    [Fintype (Space K V)]

def onFixed (h : U ≤ m.plane) (R : Type) [CommRing R] :
    m.invariants R h →ₗ[R] m.invariants R h :=
  ((g.motion.pull R R).toLinearMap.comp (m.invariants R h).subtype).codRestrict _ (by
    intro f u a
    change f.val.val (((m.action h le_rfl).send u a).map g.motion.perm) =
      f.val.val (a.map g.motion.perm)
    have he := (show (m.action h le_rfl).Constant f.val.val from f.property)
      (g.restricted u) (a.map g.motion.perm)
    simp only [Translations.send,List.map_map,Function.comp_def,g.conjugacy] at he ⊢
    exact he)

end Change
end Origin
end Primal

open Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


open TensorProduct

variable (U : Submodule (ZMod p) V) (g : Stabilizer p U)

def normSymmetry :
    LinearMap.range (norm p R U) →ₗ[R] LinearMap.range (norm p R U) :=
  letI := Fintype.ofFinite (direction p U)
  g.onImage (into_plane p U) R

def fixedSymmetry : fixed p R U →ₗ[R] fixed p R U :=
  g.onFixed (into_plane p U) R

theorem normSymmetry_apply (x : LinearMap.range (norm p R U)) :
    (normSymmetry p R U g x).val = g.motion.pull R R x.val := rfl

theorem fixedSymmetry_apply (x : fixed p R U) :
    (fixedSymmetry p R U g x).val = g.motion.pull R R x.val := rfl

theorem normFactors_symmetry (x : LinearMap.range (norm p R U)) :
    normFactors p R U (normSymmetry p R U g x) =
      TensorProduct.congr ((quotientSymmetry p U g).pull R R) ((linearSymmetry p U g).pull R R)
        (normFactors p R U x) := by
  let := Fintype.ofFinite (direction p U)
  let m := standard (ZMod p) V
  let h := into_plane p U
  change ↥(m.image R h) at x
  change factorsOnly p R U (m.invariantTensor R h (g.onImage h R x)) =
    TensorProduct.congr ((quotientSymmetry p U g).pull R R) ((linearSymmetry p U g).pull R R)
      (factorsOnly p R U (m.invariantTensor R h x))
  rw [g.invariant_natural h]
  generalize m.invariantTensor R h x = z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [factorsOnly,TensorProduct.congr_tmul]
    rw [projection_symmetry,linearFactor_symmetry]
  | add z t hz ht => rw [map_add,map_add,map_add,map_add,hz,ht]

theorem fixedFactors_symmetry (x : fixed p ℤ U) :
    fixedFactors p U (fixedSymmetry p ℤ U g x) =
      TensorProduct.congr ((quotientSymmetry p U g).pull ℤ ℤ) ((linearSymmetry p U g).pull ℤ ℤ)
        (fixedFactors p U x) := by
  let e := LinearEquiv.ofEq _ _ (integral p U).symm
  have he : e (fixedSymmetry p ℤ U g x) = normSymmetry p ℤ U g (e x) := by
    apply Subtype.ext
    rw [normSymmetry_apply]
    unfold e
    rw [value_eq,value_eq]
    rfl
  change normFactors p ℤ U (e _) = TensorProduct.congr _ _ (normFactors p ℤ U (e x))
  rw [he,normFactors_symmetry]

end Affine

end
end CommutingLifts.LieVertices.Relative
