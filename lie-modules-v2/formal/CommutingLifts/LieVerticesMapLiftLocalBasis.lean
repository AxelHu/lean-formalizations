module

public import CommutingLifts.LieVerticesMapLiftLocalRep
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# A basis test for localization and the canonical tensor model
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open scoped TensorProduct
attribute [local instance] tower

/-- Use the scalar structure carried by the localization algebra on this tensor factor. -/
@[implicit_reducible] def algebraModule (p : ℕ) [Fact p.Prime] : Module ℤ (Zp p) :=
  Algebra.toModule

attribute [local instance] algebraModule

variable {A Al : Type} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    [AddCommGroup Al] [Module (Zp p) Al] (i : A →ₗ[ℤ] Al)
    {ι : Type} (b : Basis ι ℤ A)

theorem local_of_basis (c : Basis ι (Zp p) Al) (h : ∀ a, c a = i (b a)) :
    IsLocalizedModule (primeIdeal p).primeCompl i := by
  apply (isLocalizedModule_iff_isBaseChange _ (Zp p) _).mpr
  let e := (b.baseChange (Zp p)).equiv c (Equiv.refl ι)
  refine IsBaseChange.of_equiv e ?_
  have he : (e.toLinearMap.toAddMonoidHom.comp
      (TensorProduct.mk ℤ (Zp p) A 1).toAddMonoidHom).toIntLinearMap = i := by
    apply b.ext
    intro a
    change e (1 ⊗ₜ[ℤ] b a) = i (b a)
    rw [← Basis.baseChange_apply (Zp p) b a]
    exact ((b.baseChange (Zp p)).equiv_apply a c (Equiv.refl ι)).trans (h a)
  exact LinearMap.congr_fun he

section
variable [IsLocalizedModule (primeIdeal p).primeCompl i]

def localBasis : Basis ι (Zp p) Al :=
  b.ofIsLocalizedModule (Zp p) (primeIdeal p).primeCompl i

@[simp] theorem localBasis_apply (a : ι) : localBasis (p := p) i b a = i (b a) :=
  Basis.ofIsLocalizedModule_apply (Zp p) (primeIdeal p).primeCompl i b a

end

end
end CommutingLifts.LieVertices.MapLift
