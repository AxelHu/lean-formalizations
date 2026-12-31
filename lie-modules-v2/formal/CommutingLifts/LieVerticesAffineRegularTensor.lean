module

public import CommutingLifts.LieVerticesAffineRegularInduction
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RepresentationTheory.Basic

/-!
# A regular basis and the literal left regular representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module
open scoped TensorProduct

/-- A single free orbit of basis vectors, specified by its coordinate map. -/
structure OrbitBasis {R G X : Type} [CommRing R] [Group G] [AddCommMonoid X] [Module R X]
    (ρ : Representation R G X) where
  coord : X ≃ₗ[R] (G → R)
  move (g : G) (x : X) (h : G) : coord (ρ g x) h = coord x (g⁻¹ * h)

namespace OrbitBasis

variable {R G J X Y : Type} [CommRing R] [Group G] [Group J]
    [AddCommMonoid X] [AddCommMonoid Y] [Module R X] [Module R Y]
    {ρ : Representation R G X} (b : OrbitBasis ρ)

def via (σ : Representation R G Y) (e : Y ≃ₗ[R] X)
    (h : ∀ g y, e (σ g y) = ρ g (e y)) : OrbitBasis σ where
  coord := e.trans b.coord
  move g y t := by
    change b.coord (e (σ g y)) t = _
    rw [h,b.move]
    rfl

def changeGroup (u : J ≃* G) : OrbitBasis (ρ.comp u.toMonoidHom) where
  coord := b.coord.trans (LinearEquiv.funCongrLeft R R u.toEquiv)
  move j x t := by
    change b.coord (ρ (u j) x) (u t) = b.coord x (u (j⁻¹*t))
    rw [b.move,map_mul,map_inv]

variable [Finite G]

def regular : X ≃ₗ[R] MonoidAlgebra R G :=
  b.coord.trans ((MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R G)).symm

theorem coeff (x : X) (g : G) : (b.regular x).coeff g = b.coord x g := by
  let e : MonoidAlgebra R G ≃ₗ[R] (G → R) := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R G)
  exact congrFun (e.apply_symm_apply (b.coord x)) g

theorem intertwine (g : G) (x : X) :
    b.regular (ρ g x) = Representation.leftRegular R G g (b.regular x) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro h
  exact (b.coeff _ h).trans ((b.move g x h).trans
    ((b.coeff x (g⁻¹ * h)).symm.trans (Representation.coeff_ofMulAction g (b.regular x) h).symm))

def basis : Basis G R X := (MonoidAlgebra.basis G R).map b.regular.symm

theorem regular_basis (g : G) : b.regular (b.basis g) = MonoidAlgebra.single g 1 :=
  b.regular.apply_symm_apply _

theorem action (g h : G) : ρ g (b.basis h) = b.basis (g*h) := by
  apply b.regular.injective
  rw [b.intertwine,b.regular_basis,b.regular_basis]
  exact Representation.ofMulAction_single g h 1

end OrbitBasis

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

namespace Chart.Action

variable [FiniteDimensional K W] {s : Chart K W V} (A : s.Action)
    (R : Type) [CommRing R] [Fintype (Space K W)]

def onAffine : Representation R (V ≃ₗ[K] V) (St R s.E s.Y) where
  toFun g := (A.aff R g⁻¹).toLinearMap
  map_one' := by rw [inv_one]; exact LinearMap.ext (A.aff_one R)
  map_mul' g h := by rw [mul_inv_rev]; exact LinearMap.ext (A.aff_mul R _ _)

def onBuilding : Representation R (V ≃ₗ[K] V) (B R s.H) where
  toFun g := (A.lin R g⁻¹).toLinearMap
  map_one' := by rw [inv_one]; exact LinearMap.ext (A.lin_one R)
  map_mul' g h := by rw [mul_inv_rev]; exact LinearMap.ext (A.lin_mul R _ _)

abbrev paired := (A.onAffine R).tprod (A.onBuilding R).dual

def contract (s : Chart K W V) :
    ((St R s.E s.Y) ⊗[R] Module.Dual R (B R s.H)) ≃ₗ[R] Hom R s.E s.H s.Y :=
  letI := (ordinary_free R s.H).1
  letI := (ordinary_free R s.H).2
  (TensorProduct.comm R _ _).trans (dualTensorHomEquiv R _ _)

theorem apply_contract (a : St R s.E s.Y) (b : Module.Dual R (B R s.H)) (v : B R s.H) :
    contract R s (a ⊗ₜ[R] b) v = b v • a := by
  unfold contract
  rw [LinearEquiv.trans_apply,TensorProduct.comm_tmul]
  rfl

theorem contract_move (g : V ≃ₗ[K] V) (z : (St R s.E s.Y) ⊗[R] Module.Dual R (B R s.H)) :
    contract R s (A.paired R g z) = A.op R g⁻¹ (contract R s z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a b =>
    apply LinearMap.ext
    intro v
    rw [paired,Representation.tprod_apply,TensorProduct.map_tmul,apply_contract]
    have hv : (A.lin R g⁻¹).symm v = A.lin R g v := by
      apply (A.lin R g⁻¹).injective
      rw [LinearEquiv.apply_symm_apply,← A.lin_mul,mul_inv_cancel,A.lin_one]
    change b (A.lin R g⁻¹⁻¹ v) • A.aff R g⁻¹ a =
      A.aff R g⁻¹ (contract R s (a ⊗ₜ[R] b) ((A.lin R g⁻¹).symm v))
    rw [inv_inv,hv,apply_contract,map_smul]

variable [FiniteDimensional K V]

def regularBasis : OrbitBasis (A.paired R) :=
  let χ := (A.reads R).choose
  let L : Hom R s.E s.H s.Y →ₗ[R] ((V ≃ₗ[K] V) → R) :=
    LinearMap.pi fun g => χ.comp (A.op R g).toLinearMap
  let e := LinearEquiv.ofBijective L (A.reads R).choose_spec
  { coord := (contract R s).trans e
    move := by
      intro g z h
      change χ (A.op R h (contract R s (A.paired R g z))) =
        χ (A.op R (g⁻¹*h) (contract R s z))
      rw [A.contract_move,A.op_mul] }

end Chart.Action

end
end CommutingLifts.LieVertices.AffineRegular
