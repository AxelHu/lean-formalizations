module

public import CommutingLifts.LieVerticesMapInduceCopies

/-!
# Canonical residue maps on arbitrary models of localization
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

open Smith

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M]

theorem residue_unit (s : (primeIdeal p).primeCompl) :
    IsUnit (algebraMap ℤ (Module.End ℤ M) s.val) := by
  have hs : (s.val : ZMod p) ≠ 0 := fun h =>
    Ideal.mem_primeCompl_iff.mp s.property
      (Ideal.mem_span_singleton.mpr ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp h))
  let e := LinearEquiv.smulOfNeZero (ZMod p) M _ hs
  apply (Module.End.isUnit_iff _).mpr
  have he : ⇑(algebraMap ℤ (Module.End ℤ M) s.val) = ⇑e := by
    funext x
    rw [Module.algebraMap_end_apply,← Int.cast_smul_eq_zsmul (ZMod p)]
    rfl
  rw [he]
  exact e.bijective

variable {A L : Type} [AddCommGroup A] [AddCommGroup L]
    (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]

def residue (f : A →ₗ[ℤ] M) : L →ₗ[ℤ] M :=
  IsLocalizedModule.lift (primeIdeal p).primeCompl a f (residue_unit (p := p))

@[simp] theorem residue_apply (f : A →ₗ[ℤ] M) (x : A) : residue (p := p) a f (a x) = f x :=
  IsLocalizedModule.lift_apply (primeIdeal p).primeCompl a f (residue_unit (p := p)) x

include p in
theorem residue_ext {u v : L →ₗ[ℤ] M} (h : ∀ x, u (a x) = v (a x)) : u = v :=
  IsLocalizedModule.ext (primeIdeal p).primeCompl a (residue_unit (p := p)) (LinearMap.ext h)

theorem residue_unique (f : A →ₗ[ℤ] M) (u : L →ₗ[ℤ] M) (h : ∀ x, u (a x) = f x) :
    u = residue (p := p) a f :=
  residue_ext (p := p) a (fun x => (h x).trans (residue_apply a f x).symm)

end
end CommutingLifts.LieVertices.MapInduce
