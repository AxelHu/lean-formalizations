module
public import CommutingLifts.LieVerticesWordImage

/-!
# An explicit normalizer-equivariant algebra comparison for every fixed-point-free involution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open Dynkin Actual MonoidAlgebra Equiv

variable {K : Type} [Field K] {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n}

namespace Frame

variable (F : Frame P z m)


open Involution Differential Module

variable [CharP K 2]

def extract (K : Type) [Field K] [CharP K 2] (F : Frame P z m) :
    LinearMap.ker (delta K (lie K n) z) →ₗ[K] F.target K :=
  (LinearEquiv.ofInjective _ F.faithful_model).symm.toLinearMap.comp
    ((record K z).codRestrict (LinearMap.range (F.model K)) F.from_fixed)

theorem extract_spec (x : LinearMap.ker (delta K (lie K n) z)) :
    F.model K (F.extract K x) = record K z x := by
  let l := LinearEquiv.ofInjective (F.model K) F.faithful_model
  let y : LinearMap.range (F.model K) := ⟨record K z x, F.from_fixed x⟩
  exact congrArg Subtype.val (l.apply_symm_apply y)

theorem extract_onto : Function.Surjective (F.extract K) := by
  intro u
  have hu : F.model K u ∈ LinearMap.range (record K z) := by
    rw [F.image]
    exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,F.faithful_model ((F.extract_spec x).trans hx)⟩

theorem extract_kernel :
    boundaries (delta K (lie K n) z) = LinearMap.ker (F.extract K) := by
  ext x
  change x.val ∈ LinearMap.range (delta K (lie K n) z) ↔ F.extract K x = 0
  rw [← F.faithful_model.eq_iff,map_zero,F.extract_spec]
  exact (F.pairAt.kernel_exact F.positive x.val ((fixed_iff _).mp x.property)).symm

theorem extract_action (g : NormGroup P) (x : LinearMap.ker (delta K (lie K n) z)) :
    F.extract K ⟨act K _ _ g.val x.val,translated F.pair g x⟩ =
      act K _ _ (toWeyl P g) (F.extract K x) := by
  apply F.faithful_model
  rw [F.extract_spec]
  change diagonal z (readLie K n (act K _ _ g.val x.val)) =
    value (F.includeTarget K (act K _ _ (toWeyl P g) _))
  rw [read_action,F.action]
  exact commute_diag z g.val (Involution.central F.pair g) _ _ (F.extract_spec x).symm

def algebra (K : Type) [Field K] [CharP K 2] (F : Frame P z m) :
    Brauer P (End K (lie K n)) ≃+* End K (F.target K) :=
  Involution.transport (F.extract K) F.pair F.extract_kernel F.extract_onto

theorem equivariant (g : NormGroup P) (u : Brauer P (End K (lie K n))) :
    F.algebra K (normalAct g u) = toWeyl P g • F.algebra K u :=
  natural (F.extract K) F.pair F.extract_kernel F.extract_onto F.extract_action g u

end Frame

end Word

end LieVertices

end
end CommutingLifts
