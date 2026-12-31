module
public import CommutingLifts.LieVerticesOrbitRankModels
public import CommutingLifts.LieVerticesMapLiftCriterion

/-!
# From equality of centralizer ranks to lifting every off-diagonal block.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms MapLift Cancellation
namespace OrbitRank

variable {G A B Aq Bq Ap Bp : Type}
    [Group G] [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    [AddCommGroup Aq] [Module ℚ Aq] [AddCommGroup Bq] [Module ℚ Bq]
    [AddCommGroup Ap] [AddCommGroup Bp]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
    {ρq : Representation ℚ G Aq} {σq : Representation ℚ G Bq}
    {aq : A →ₗ[ℤ] Aq} {bq : B →ₗ[ℤ] Bq} {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ρp : Representation (ZMod p) G Ap} {σp : Representation (ZMod p) G Bp}
    (haq : Change ρ ρq aq) (hbq : Change σ σq bq)
    (hap : Change ρ ρp ap) (hbp : Change σ σp bp)

theorem fixed_eq {T M : Type} [Field T] [AddCommGroup M] [Module T M]
    (τ : Representation T G M) : fixed (τ.linHom τ) = hom τ τ :=
  Submodule.ext (fun u => stable τ u)

include haq hbq hap hbp in
theorem block (hd : finrank (ZMod p) (fixed ((ρp.prod σp).linHom (ρp.prod σp))) =
    finrank ℚ (fixed ((ρq.prod σq).linHom (ρq.prod σq))))
    (u : Ap →ₗ[ZMod p] Bp) (hu : u ∈ hom ρp σp) :
    ∃ v : A →ₗ[ℤ] B, v ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (v x) := by
  rw [fixed_eq, fixed_eq] at hd
  let w := (LinearMap.inr (ZMod p) Ap Bp).comp (u.comp (LinearMap.fst (ZMod p) Ap Bp))
  have hw : w ∈ hom (ρp.prod σp) (ρp.prod σp) := by
    rintro g ⟨x,y⟩
    change ((0 : Ap), u (ρp g x)) = (ρp g 0, σp g (u x))
    rw [hu g x,map_zero]
  obtain ⟨z,hz,e⟩ := lift (haq.prod hbq) (haq.prod hbq) (hap.prod hbp) (hap.prod hbp)
    hd.le w hw
  refine ⟨(LinearMap.snd ℤ A B).comp (z.comp (LinearMap.inl ℤ A B)),?_,?_⟩
  · intro g x
    have h := congrArg Prod.snd (hz g (x,0))
    change (z (ρ g x, σ g 0)).2 = σ g (z (x,0)).2 at h
    rw [map_zero] at h
    exact h
  · intro x
    exact congrArg Prod.snd (e (x,0))

end OrbitRank

end LieVertices

end
end CommutingLifts
