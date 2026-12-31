module
public import CommutingLifts.LieVerticesHigherOrbitCohomology
public import CommutingLifts.LieVerticesShapiro

/-!
# Stable invariants split over a representation decomposition.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Higher
namespace TransferZero

variable {R G I A : Type} [CommRing R] [Group G] [Fintype G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {ρ : Rep R G A} {σ : ∀ i, Rep R G (N i)} (D : Components ρ σ)

omit [Fintype G] in
def point (i : I) : fixed ρ →ₗ[R] fixed (σ i) :=
  ((D.coord i).comp (fixed ρ).subtype).codRestrict _ (fun x g => by
    change σ i g (D.e x.val i) = D.e x.val i
    rw [← D.move,x.property g])

theorem norm_coord (i : I) (x : A) : D.e (ρ.norm x) i = (σ i).norm (D.e x i) := by
  change D.coord i (ρ.norm x) = _
  rw [norm_apply,norm_apply,map_sum]
  exact sum_congr rfl (fun g _ => D.move g x i)

def read : fixed ρ →ₗ[R] (∀ i, Tate (σ i)) :=
  LinearMap.pi fun i => (Norms.image (σ i)).mkQ.comp (point D i)

theorem kernel : (read D).ker = Norms.image ρ := by
  ext x
  constructor
  · intro h
    have he (i : I) : (point D i x).val ∈ (σ i).norm.range :=
      (Submodule.Quotient.mk_eq_zero (Norms.image (σ i))).mp
        (congrFun (LinearMap.mem_ker.mp h) i)
    choose y hy using he
    refine ⟨D.e.symm y,D.e.injective ?_⟩
    funext i
    rw [norm_coord,D.e.apply_symm_apply]
    exact hy i
  · rintro ⟨y,hy⟩
    apply LinearMap.mem_ker.mpr
    funext i
    refine (Submodule.Quotient.mk_eq_zero (Norms.image (σ i))).mpr ⟨D.e y i,?_⟩
    change (σ i).norm (D.e y i) = D.e x.val i
    change ρ.norm y = x.val at hy
    rw [← norm_coord,hy]

theorem onto : Function.Surjective (read D) := by
  intro y
  choose x hx using fun i => Submodule.Quotient.mk_surjective (Norms.image (σ i)) (y i)
  let a := D.e.symm (fun i => (x i).val)
  have h : a ∈ fixed ρ := by
    intro g
    apply D.e.injective
    funext i
    rw [D.move]
    unfold a
    rw [D.e.apply_symm_apply]
    exact (x i).property g
  refine ⟨⟨a,h⟩,?_⟩
  funext i
  have k : point D i ⟨a,h⟩ = x i :=
    Subtype.ext (congrFun (D.e.apply_symm_apply (fun j => (x j).val)) i)
  exact (congrArg (Norms.image (σ i)).mkQ k).trans (hx i)

def factors : Tate ρ ≃ₗ[R] (∀ i, Tate (σ i)) :=
  (Submodule.quotEquivOfEq _ _ (kernel D).symm).trans
    ((read D).quotKerEquivOfSurjective (onto D))

end TransferZero

end LieVertices

end
end CommutingLifts
