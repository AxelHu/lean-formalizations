module

public import CommutingLifts.LieVerticesMapLiftTensor

/-!
# Simultaneous lifting in the canonical tensor realizations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

attribute [local instance] tensor_local


variable {G A B Aq Bq Ap Bp : Type}
    [Group G] [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    [AddCommGroup Aq] [Module ℚ Aq] [AddCommGroup Bq] [Module ℚ Bq]
    [AddCommGroup Ap] [AddCommGroup Bp]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
    {ρq : Representation ℚ G Aq} {σq : Representation ℚ G Bq}
    {aq : A →ₗ[ℤ] Aq} {bq : B →ₗ[ℤ] Bq} {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    (haq : Change ρ ρq aq) (hbq : Change σ σq bq)

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ρp : Representation (ZMod p) G Ap} {σp : Representation (ZMod p) G Bp}
    (hap : Change ρ ρp ap) (hbp : Change σ σp bp)

include haq hbq hap hbp in
theorem lift_tensor (hd : finrank (ZMod p) (hom ρp σp) ≤ finrank ℚ (hom ρq σq))
    (u : Ap ≃ₗ[ZMod p] Bp) (hu : u.toLinearMap ∈ hom ρp σp) :
    ∃ (v : A →ₗ[ℤ] B) (e : tensorModel p A ≃ₗ[Zp p] tensorModel p B),
      v ∈ hom ρ σ ∧ (∀ x, u (ap x) = bp (v x)) ∧
      e.toLinearMap ∈ hom (tensorRep p ρ) (tensorRep p σ) ∧
      ∀ x, e (tensor p A x) = tensor p B (v x) :=
  lift_iso haq hbq hap hbp (tensor p A) (tensor p B)
    (fun g x => (tensorRep_apply p ρ g x).symm)
    (fun g y => (tensorRep_apply p σ g y).symm) hd u hu

end
end CommutingLifts.LieVertices.MapLift
