module

public import CommutingLifts.LieVerticesAffineRegularReduced
public import CommutingLifts.LieVerticesIntegralAffine

/-!
# The elementary abelian source lattice and its full automorphism group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Relative.Primal
open scoped TensorProduct Relative.Affine

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (h : Source.Elementary G p)

namespace Elementary

/-- A group automorphism is automatically linear over the prime field. -/
def gl :
    letI := h.abelian
    letI := h.vector
    MulAut G ≃* (Additive G ≃ₗ[ZMod p] Additive G) :=
  letI := h.abelian
  letI := h.vector
  { toFun g := { MulEquiv.toAdditive g with map_smul' := ZMod.map_smul (MulEquiv.toAdditive g) }
    invFun e := MulEquiv.toAdditive.symm e.toAddEquiv
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl }

def subspaces :
    letI := h.abelian
    letI := h.vector
    Subgroup G ≃o Submodule (ZMod p) (Additive G) :=
  letI := h.abelian
  letI := h.vector
  Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p)

variable [Fintype G] (R : Type) [CommRing R]

abbrev St :=
  letI := h.abelian
  letI := h.vector
  ↥(Building (ZMod p) R (Additive G))

/-- Left action on the given integral affine lattice at any coefficients. -/
def affine : Representation R (MulAut G) (h.lattice R) :=
  letI := h.abelian
  letI := h.vector
  (affineRep (ZMod p) R (Additive G)).comp (gl h).toMonoidHom

def linear : Representation R (MulAut G) (St h R) :=
  letI := h.abelian
  letI := h.vector
  (buildingRep (ZMod p) R (Additive G)).comp (gl h).toMonoidHom

abbrev tensor := (affine h R).tprod (linear h R).dual

/-- Integral regularity of the affine lattice tensored with the dual of
ordinary building homology. Includes every commutative coefficient ring. -/
def regular : OrbitBasis (tensor h R) :=
  letI := h.abelian
  letI := h.vector
  (regularBasis (ZMod p) R (Additive G)).changeGroup (gl h)

theorem regular_move (g : MulAut G) (x : h.lattice R ⊗[R] Module.Dual R (St h R)) :
    (regular h R).regular (tensor h R g x) =
      Representation.leftRegular R (MulAut G) g ((regular h R).regular x) :=
  (regular h R).intertwine g x

theorem regular_orbit (g k : MulAut G) :
    tensor h R g ((regular h R).basis k) = (regular h R).basis (g*k) :=
  (regular h R).action g k

theorem affine_apply (g : MulAut G) (x : h.lattice R) :
    letI := h.abelian
    letI := h.vector
    ∀ a, (affine h R g x).val a = x.val (a.map (relabel (diag ((gl h) g)⁻¹)).e) := by
  let := h.abelian
  let := h.vector
  exact affine_at (ZMod p) R (Additive G) ((gl h) g) x

theorem linear_apply (g : MulAut G) (x : St h R) :
    letI := h.abelian
    letI := h.vector
    ∀ a, (linear h R g x).val a = x.val (a.map (relabel ((gl h) g)⁻¹).e) := by
  let := h.abelian
  let := h.vector
  exact building_at (ZMod p) R (Additive G) ((gl h) g) x

theorem reduce_move (g : MulAut G) (x : h.lattice ℤ) :
    h.reduceMap R (affine h ℤ g x) = affine h R g (h.reduceMap R x) := by
  let := h.abelian
  let := h.vector
  apply Subtype.ext
  funext a
  rw [affine_apply]
  rfl

end Elementary

end
end CommutingLifts.LieVertices.AffineRegular
