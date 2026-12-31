module

public import CommutingLifts.LieVerticesMapLiftSubspace

/-!
# Equivariance is saturated and detected by rational coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {G A B V W K : Type} [Group G] [AddCommGroup A] [AddCommGroup B]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}

theorem saturated [Free ℤ B] (ρ : Representation ℤ G A) (σ : Representation ℤ G B) :
    Saturated (hom ρ σ) := by
  apply saturated_iff.mpr
  intro u k hk hu g x
  have he := hu g x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul] at he
  exact smul_right_injective B hk he

variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Free ℤ A] [Module.Finite ℤ A] {a : A →ₗ[ℤ] V} {b : B →ₗ[ℤ] W}
    {τ : Representation K G V} {υ : Representation K G W}

theorem maps_hom (ha : Change ρ τ a) (hb : Change σ υ b) (u : A →ₗ[ℤ] B)
    (hu : u ∈ hom ρ σ) : maps ha.toExtension b u ∈ hom τ υ := by
  intro g y
  let z := maps ha.toExtension b u
  have he : z.comp (τ g) = (υ g).comp z := by
    apply map_ext ha.toExtension
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← ha.move]
    unfold z
    rw [maps_apply,maps_apply,hu g x,hb.move]
  exact LinearMap.congr_fun he y

variable [Free ℤ B] [Module.Finite ℤ B] [Module ℚ V] [Module ℚ W]
    {ρq : Representation ℚ G V} {σq : Representation ℚ G W}

theorem rational_hom (ha : Change ρ ρq a) (hb : Change σ σq b) (u : A →ₗ[ℤ] B) :
    u ∈ hom ρ σ ↔ maps ha.toExtension b u ∈ hom ρq σq := by
  refine ⟨maps_hom ha hb u,?_⟩
  intro h g x
  apply injective hb.toExtension
  rw [hb.move,← maps_apply ha.toExtension b u,← maps_apply ha.toExtension b u,ha.move]
  exact h g _

end
end CommutingLifts.LieVertices.MapLift
