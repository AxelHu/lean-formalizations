module

public import CommutingLifts.LieVerticesMapLiftIntertwine

/-!
# Equivariant integral lifting under a dimension comparison
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {G A B Aq Bq Ap Bp : Type}
    [Group G] [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    [AddCommGroup Aq] [Module ℚ Aq] [AddCommGroup Bq] [Module ℚ Bq]
    [AddCommGroup Ap] [AddCommGroup Bp]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
    {ρq : Representation ℚ G Aq} {σq : Representation ℚ G Bq}
    {aq : A →ₗ[ℤ] Aq} {bq : B →ₗ[ℤ] Bq} {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    (haq : Change ρ ρq aq) (hbq : Change σ σq bq)

theorem extension_rational_hom :
    Extension ℚ (inside (maps haq.toExtension bq)
      (maps_hom haq hbq)) :=
  rational_extension (extension_maps haq.toExtension hbq.toExtension)
    (saturated ρ σ) (rational_hom haq hbq)

section
variable {K : Type} [Field K] [Module K Ap] [Module K Bp]
    {τ : Representation K G Ap} {υ : Representation K G Bp}

include haq hbq in
theorem extension_hom (ha : Change ρ τ ap) (hb : Change σ υ bp)
    (hd : finrank K (hom τ υ) ≤ finrank ℚ (hom ρq σq)) :
    Extension K (inside (maps ha.toExtension bp) (maps_hom ha hb)) :=
  subspace_extension (extension_maps haq.toExtension hbq.toExtension)
    (saturated ρ σ) (rational_hom haq hbq)
    (extension_maps ha.toExtension hb.toExtension) (maps_hom ha hb) hd

end

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ρp : Representation (ZMod p) G Ap} {σp : Representation (ZMod p) G Bp}
    (hap : Change ρ ρp ap) (hbp : Change σ σp bp)

include haq hbq hap hbp in
/-- No finiteness or order assumption on the group is needed. -/
theorem lift (hd : finrank (ZMod p) (hom ρp σp) ≤ finrank ℚ (hom ρq σq))
    (u : Ap →ₗ[ZMod p] Bp) (hu : u ∈ hom ρp σp) :
    ∃ v : A →ₗ[ℤ] B, v ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (v x) := by
  obtain ⟨v,hv⟩ := surjective (extension_hom haq hbq hap hbp hd) ⟨u,hu⟩
  have he : maps hap.toExtension bp v.val = u := congrArg Subtype.val hv
  exact ⟨v.val,v.property,fun x =>
    (LinearMap.congr_fun he (ap x)).symm.trans (maps_apply hap.toExtension bp v.val x)⟩

end
end CommutingLifts.LieVertices.MapLift
