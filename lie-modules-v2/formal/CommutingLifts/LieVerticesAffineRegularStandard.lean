module

public import CommutingLifts.LieVerticesAffineRegularDirection
public import CommutingLifts.LieVerticesRelativeOrigin

/-!
# The diagonal group on actual affine and ordinary homology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Submodule OrderDual Relative.Primal
open scoped TensorProduct

section

variable {R G X Y U V : Type} [CommRing R] [Group G]
    [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid U] [AddCommMonoid V]
    [Module R X] [Module R Y] [Module R U] [Module R V]

def reindex (e : X ≃ₗ[R] Y) (ρ : Representation R G Y) : Representation R G X where
  toFun g := e.symm.toLinearMap.comp ((ρ g).comp e.toLinearMap)
  map_one' := by
    rw [map_one]
    exact LinearMap.ext fun _ => e.symm_apply_apply _
  map_mul' g h := by
    rw [map_mul]
    apply LinearMap.ext
    intro x
    change e.symm (ρ g (ρ h (e x))) = e.symm (ρ g (e (e.symm (ρ h (e x)))))
    rw [e.apply_symm_apply]

theorem reindex_at (e : X ≃ₗ[R] Y) (ρ : Representation R G Y) (g : G) (x : X) :
    e (reindex e ρ g x) = ρ g (e x) := e.apply_symm_apply _

def OrbitBasis.tensor {ρ : Representation R G Y} {τ : Representation R G V}
    (b : OrbitBasis (ρ.tprod τ)) (ρ' : Representation R G X) (τ' : Representation R G U)
    (e : X ≃ₗ[R] Y) (f : U ≃ₗ[R] V)
    (he : ∀ g x, e (ρ' g x) = ρ g (e x)) (hf : ∀ g u, f (τ' g u) = τ g (f u)) :
    OrbitBasis (ρ'.tprod τ') :=
  b.via _ (TensorProduct.congr e f) (by
    intro g z
    induction z using TensorProduct.inductionOn with
    | tmul x u =>
      rw [Representation.tprod_apply,TensorProduct.map_tmul,TensorProduct.congr_tmul,
        he,hf,TensorProduct.congr_tmul,Representation.tprod_apply,TensorProduct.map_tmul]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add])

def OrbitBasis.reindexPair {ρ : Representation R G Y} {τ : Representation R G V}
    (b : OrbitBasis (ρ.tprod τ.dual)) (e : X ≃ₗ[R] Y) (f : V ≃ₗ[R] U) :
    OrbitBasis ((reindex e ρ).tprod (reindex f.symm τ).dual) :=
  b.tensor _ _ e f.dualMap (reindex_at _ _) (by
    intro g l
    apply LinearMap.ext
    intro v
    change l (f (τ g⁻¹ (f.symm (f v)))) = l (f (τ g⁻¹ v))
    rw [LinearEquiv.symm_apply_apply])

end

variable (K R V : Type) [Field K] [CommRing R] [AddCommGroup V] [Module K V]

def full : Chart K (K × V) V := ⟨LinearMap.id,Function.surjective_id⟩

def diagonalAction : (full K V).Action where
  lift := { toFun := diag
            map_one' := rfl
            map_mul' _ _ := rfl }
  fixed _ _ := rfl
  linear _ _ := rfl

variable [FiniteDimensional K V] [Fintype (Space K (K × V))] [Fintype (Space K V)]

abbrev M := Primal.relative R (standard K V).plane
abbrev Building := B R (⊤ : Space K V)

def identify : M K R V ≃ₗ[R] St R (full K V).E (full K V).Y :=
  LinearEquiv.ofEq _ _ (by
    have he : (full K V).E = ⊤ := congrArg toDual LinearMap.ker_id
    rw [he]
    rfl)

def direction :
    B R (full K V).H ≃ₗ[R] Building K R V :=
  Direction.read (interval (full K V).space_onto rfl) R

def affineRep : Representation R (V ≃ₗ[K] V) (M K R V) :=
  reindex (identify K R V) ((diagonalAction K V).onAffine R)

def buildingRep : Representation R (V ≃ₗ[K] V) (Building K R V) :=
  reindex (direction K R V).symm ((diagonalAction K V).onBuilding R)

omit [Fintype (Space K V)] in
theorem affine_at (g : V ≃ₗ[K] V) (f : M K R V) (a : List (Space K (K × V))) :
    (affineRep K R V g f).val a = f.val (a.map (relabel (diag g⁻¹)).e) := rfl

theorem building_at (g : V ≃ₗ[K] V) (f : Building K R V) (a : List (Space K V)) :
    (buildingRep K R V g f).val a = f.val (a.map (relabel g⁻¹).e) := by
  obtain ⟨w,rfl⟩ := (direction K R V).surjective f
  change ((direction K R V) (((diagonalAction K V).onBuilding R) g
    ((direction K R V).symm (direction K R V w)))).val a = _
  rw [LinearEquiv.symm_apply_apply]
  let c := interval (full K V).space_onto rfl
  change w.val ((a.map c.up).map (relabel (diag g⁻¹)).e) =
    w.val ((a.map (relabel g⁻¹).e).map c.up)
  rw [List.map_map,List.map_map]
  have he : ⇑(relabel (diag g⁻¹)).e ∘ c.up = c.up ∘ ⇑(relabel g⁻¹).e :=
    funext (relabel_up (full K V).space_onto g⁻¹ (diag g⁻¹) (fun _ => rfl))
  rw [he]

abbrev tensorRep := (affineRep K R V).tprod (buildingRep K R V).dual

/-- Regularity, with no characteristic restrictions and including rank zero.
The affine factor is homology. The linear factor is the cohomology of the
ordinary building, realized as the dual of its top homology. -/
def regularBasis : OrbitBasis (tensorRep K R V) :=
  ((diagonalAction K V).regularBasis R).reindexPair (identify K R V) (direction K R V)

end
end CommutingLifts.LieVertices.AffineRegular
