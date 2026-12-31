module

public import CommutingLifts.LieVerticesMapInduceMatch
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Transport of equivalences along arbitrary scalar extensions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem base_pi {I : Type} [Fintype I] {M N : I → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, Module S (N i)] [∀ i, IsScalarTower R S (N i)]
    {f : ∀ i, M i →ₗ[R] N i} (h : ∀ i, IsBaseChange S (f i)) :
    IsBaseChange S (LinearMap.piMap f) := by
  refine IsBaseChange.of_equiv ((TensorProduct.piRight R S S M).trans
    (LinearEquiv.piCongrRight fun i => (h i).equiv)) ?_
  intro x
  funext i
  exact ((h i).equiv_tmul 1 (x i)).trans (one_smul _ _)

variable {A B C D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module S C] [IsScalarTower R S C]
    [AddCommGroup D] [Module R D] [Module S D] [IsScalarTower R S D]
    {a : A →ₗ[R] C} {b : B →ₗ[R] D}
    (ha : IsBaseChange S a) (hb : IsBaseChange S b) (e : A ≃ₗ[R] B)

def baseEquiv : C ≃ₗ[S] D :=
  ha.equiv.symm.trans ((e.baseChange R S A B).trans hb.equiv)

@[simp] theorem baseEquiv_apply (x : A) : baseEquiv ha hb e (a x) = b (e x) := by
  simp only [baseEquiv,LinearEquiv.trans_apply,IsBaseChange.equiv_symm_apply,
    LinearEquiv.baseChange_tmul,IsBaseChange.equiv_tmul,one_smul]

variable {G : Type} [Group G] {ρ : Representation R G A} {τ : Representation R G B}
    {ρ' : Representation S G C} {τ' : Representation S G D}

theorem baseEquiv_move (he : e.toLinearMap ∈ MapLift.hom ρ τ)
    (ha' : ∀ t x, a (ρ t x) = ρ' t (a x)) (hb' : ∀ t y, b (τ t y) = τ' t (b y)) :
    (baseEquiv ha hb e).toLinearMap ∈ MapLift.hom ρ' τ' := by
  intro t y
  let d := baseEquiv ha hb e
  have h : d.toLinearMap.comp (ρ' t) = (τ' t).comp d.toLinearMap := by
    apply ha.algHom_ext
    intro x
    change d (ρ' t (a x)) = τ' t (d (a x))
    unfold d
    rw [← ha',baseEquiv_apply,baseEquiv_apply,← hb']
    exact congrArg b (he t x)
  exact LinearMap.congr_fun h y

end
end CommutingLifts.LieVertices.MapInduce
