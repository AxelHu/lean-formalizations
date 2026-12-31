module

public import CommutingLifts.LieVerticesFiniteGlueSeparation
public import Mathlib.LinearAlgebra.Pi

/-!
# A finite module is the product of all its localizations at maximal ideals
-/

@[expose] public section

namespace CommutingLifts.LieVertices.FiniteGlue
noncomputable section

open Finset
open scoped Classical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {A : MaximalSpectrum R → Type*} [∀ q, AddCommGroup (A q)] [∀ q, Module R (A q)]
  (f : ∀ q, M →ₗ[R] A q) [∀ q : MaximalSpectrum R, IsLocalizedModule q.asIdeal.primeCompl (f q)]

/-- Injectivity does not require finiteness. A nonzero vector has a proper annihilator. -/
theorem diagonal_injective : Function.Injective (LinearMap.pi f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ I := Submodule.eq_top_iff'.mp h 1
    change (1 : R) • x = 0 at h1
    exact hn ((one_smul R x).symm.trans h1)
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal I hI
  let Q : MaximalSpectrum R := ⟨J, hJ⟩
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff Q.asIdeal.primeCompl (f Q)).mp
    (show f Q x = 0 from congrFun hx Q)
  exact s.property (hle (show (s : R) ∈ I from hs))

variable [Finite M]

/-- Every family, even over an infinite maximal spectrum, has a simultaneous lift.
Otherwise one bad coordinate for each possible lift would give a finite obstruction. -/
theorem diagonal_surjective : Function.Surjective (LinearMap.pi f) := by
  intro y
  suffices ∃ x : M, ∀ q, f q x = y q by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, funext hx⟩
  by_contra! h
  choose bad hbad using h
  let _ := Fintype.ofFinite M
  obtain ⟨x, hx⟩ := prescribe f (univ.image bad) y
  exact hbad x (hx _ (mem_image_of_mem _ (mem_univ x)))

/-- The canonical product decomposition, with no choice of maximal ideals or exponents. -/
def productEquiv : M ≃ₗ[R] ∀ q, A q :=
  LinearEquiv.ofBijective (LinearMap.pi f) ⟨diagonal_injective f, diagonal_surjective f⟩

@[simp]
theorem productEquiv_apply (x : M) (q : MaximalSpectrum R) :
    productEquiv f x q = f q x := rfl

@[simp]
theorem productEquiv_symm_apply (y : ∀ q, A q) (q : MaximalSpectrum R) :
    f q ((productEquiv f).symm y) = y q :=
  congrFun ((productEquiv f).apply_symm_apply y) q

variable {N : Type*} [AddCommGroup N] [Module R N] [Finite N]
  {B : MaximalSpectrum R → Type*} [∀ q, AddCommGroup (B q)] [∀ q, Module R (B q)]
  (g : ∀ q, N →ₗ[R] B q) [∀ q : MaximalSpectrum R, IsLocalizedModule q.asIdeal.primeCompl (g q)]

/-- Local equivalences glue, and may even be supplied as equivalences over the base ring. -/
def glueEquiv (e : ∀ q, A q ≃ₗ[R] B q) : M ≃ₗ[R] N :=
  (productEquiv f).trans ((LinearEquiv.piCongrRight e).trans (productEquiv g).symm)

@[simp]
theorem glueEquiv_apply (e : ∀ q, A q ≃ₗ[R] B q) (q : MaximalSpectrum R) (x : M) :
    g q (glueEquiv f g e x) = e q (f q x) := by
  simp only [glueEquiv, LinearEquiv.trans_apply, productEquiv_symm_apply,
    LinearEquiv.piCongrRight_apply, productEquiv_apply]

include f g in
/-- Local-to-global isomorphism for arbitrary localization models. -/
theorem of_localized (h : ∀ q, Nonempty (A q ≃ₗ[R] B q)) : Nonempty (M ≃ₗ[R] N) :=
  ⟨glueEquiv f g (fun q => Classical.choice (h q))⟩

end
end CommutingLifts.LieVertices.FiniteGlue
