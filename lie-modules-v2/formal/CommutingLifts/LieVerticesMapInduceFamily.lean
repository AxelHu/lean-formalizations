module

public import CommutingLifts.LieVerticesMapInduceReciprocity

/-!
# The coordinatewise action and the inverse of a decomposition
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G I A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (ρ : Representation R G A) (τ : ∀ i, Representation R G (N i))

def family : Representation R G (∀ i, N i) where
  toFun t := LinearMap.piMap (fun i => τ i t)
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change τ i 1 (x i) = x i
    rw [map_one,one_apply_eq_self]
  map_mul' t u := by
    apply LinearMap.ext
    intro x
    funext i
    change τ i (t*u) (x i) = τ i t (τ i u (x i))
    rw [map_mul,mul_apply_eq_comp]

@[simp] theorem family_apply (t : G) (x : ∀ i, N i) (i : I) :
    family τ t x i = τ i t (x i) := rfl

def incl (R : Type) [CommRing R] {I : Type} (N : I → Type)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (i : I) :
    N i →ₗ[R] (∀ j, N j) := LinearMap.single R N i

theorem incl_move (i : I) :
    incl R N i ∈ MapLift.hom (τ i) (family τ) := by
  intro t x
  funext j
  change Pi.single i (τ i t x) j = τ j t (Pi.single i x j)
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem sum_incl [Fintype I] (x : ∀ i, N i) :
    ∑ i, incl R N i (x i) = x := by
  funext j
  change LinearMap.proj (R := R) (φ := N) j (∑ i, incl R N i (x i)) = x j
  rw [map_sum,sum_eq_single_of_mem j (mem_univ j)]
  · exact Pi.single_eq_same j (x j)
  intro i _ h
  exact Pi.single_eq_of_ne h.symm (x i)

theorem inverse_move (D : Higher.Components ρ τ) :
    D.e.symm.toLinearMap ∈ MapLift.hom (family τ) ρ := by
  intro t x
  apply D.e.injective
  change D.e (D.e.symm (family τ t x)) = D.e (ρ t (D.e.symm x))
  rw [D.e.apply_symm_apply]
  funext i
  rw [D.move,D.e.apply_symm_apply,family_apply]

def from_inverse (e : (∀ i, N i) ≃ₗ[R] A) (h : e.toLinearMap ∈ MapLift.hom (family τ) ρ) :
    Higher.Components ρ τ where
  e := e.symm
  move t x i := by
    have he : family τ t (e.symm x) = e.symm (ρ t x) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (h t _).trans (congrArg (ρ t) (e.apply_symm_apply x))
    exact congrFun he.symm i

end
end CommutingLifts.LieVertices.MapInduce
