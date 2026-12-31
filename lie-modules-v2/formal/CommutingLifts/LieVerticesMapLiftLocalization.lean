module

public import CommutingLifts.LieVerticesMapLiftRegular
public import CommutingLifts.LieVerticesSmithAtPrime
public import Mathlib.RingTheory.Localization.Module

/-!
# Transport through arbitrary models of the two local lattices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {A B Al Bl : Type} [AddCommGroup A] [AddCommGroup B]
    {p : ℕ} [Fact p.Prime] [AddCommGroup Al] [AddCommGroup Bl]
    [Module (Zp p) Al] [Module (Zp p) Bl]
    (i : A →ₗ[ℤ] Al) (j : B →ₗ[ℤ] Bl)
    [IsLocalizedModule (primeIdeal p).primeCompl i]
    [IsLocalizedModule (primeIdeal p).primeCompl j]

/-- The algebra action on the localized ring is compatible with integral repeated addition. -/
theorem tower (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (Zp p) V] :
    @IsScalarTower ℤ (Zp p) V (Algebra.toSMul : SMul ℤ (Zp p)) _ _ := by
  refine @IsScalarTower.mk ℤ (Zp p) V (Algebra.toSMul : SMul ℤ (Zp p)) _ _ (fun n r x => ?_)
  rw [Algebra.smul_def, mul_smul, show (algebraMap ℤ (Zp p)) n = (n : Zp p) by
    simpa only [Int.cast_id] using map_intCast (algebraMap ℤ (Zp p)) n,
    Int.cast_smul_eq_zsmul]

attribute [local instance] tower

def localMap : (A →ₗ[ℤ] B) →ₗ[ℤ] (Al →ₗ[Zp p] Bl) :=
  IsLocalizedModule.mapExtendScalars (primeIdeal p).primeCompl i j (Zp p)

@[simp] theorem localMap_apply (v : A →ₗ[ℤ] B) (x : A) :
    localMap (p := p) i j v (i x) = j (v x) :=
  IsLocalizedModule.map_apply (primeIdeal p).primeCompl i j v x

theorem localMap_surjective (v : A →ₗ[ℤ] B)
    (h : ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ ∀ y, k • y ∈ v.range) :
    Function.Surjective (localMap (p := p) i j v) := by
  obtain ⟨k,hk,ht⟩ := h
  let c : (primeIdeal p).primeCompl :=
    ⟨k,Ideal.mem_primeCompl_iff.mpr (mt Ideal.mem_span_singleton.mp hk)⟩
  intro y
  obtain ⟨⟨b,d⟩,hd⟩ := IsLocalizedModule.surj (primeIdeal p).primeCompl j y
  obtain ⟨a,ha⟩ := ht b
  refine ⟨IsLocalizedModule.mk' i a (c*d),?_⟩
  change IsLocalizedModule.map (primeIdeal p).primeCompl i j v
    (IsLocalizedModule.mk' i a (c*d)) = y
  rw [IsLocalizedModule.map_mk']
  apply IsLocalizedModule.smul_injective j (c*d)
  change (c*d) • IsLocalizedModule.mk' j (v a) (c*d) = (c*d) • y
  rw [IsLocalizedModule.mk'_cancel',ha,map_smul,mul_smul]
  exact congrArg (fun z : Bl => k • z) hd.symm

include j in
theorem local_ext {u v : Al →ₗ[Zp p] Bl} (h : ∀ x, u (i x) = v (i x)) : u = v := by
  apply LinearMap.restrictScalars_injective ℤ
  apply IsLocalizedModule.linearMap_ext (primeIdeal p).primeCompl i j
  exact LinearMap.ext h

end
end CommutingLifts.LieVertices.MapLift
