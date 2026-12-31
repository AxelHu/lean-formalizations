module
public import CommutingLifts.LieVerticesOrbitRankRational

/-!
# Centralizers of actual representations over the prime field.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module LinearMap
namespace OrbitRank

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

open Norms Actual FlagAction MulAction

theorem equiv (ρ : Representation K G V) :
    Nonempty (fixed (ρ.linHom ρ) ≃ invariantRing G (End K ρ.asModule)) := by
  let e := ρ.asModuleEquiv.symm
  have he (g : G) (x : V) : e (ρ g x) = MonoidAlgebra.of K G g • e x :=
    ρ.asModuleEquiv_symm_map_rho g x
  refine ⟨Equiv.subtypeEquiv e.conj.toEquiv ?_⟩
  intro f
  change (∀ g, ρ.linHom ρ g f = f) ↔ ∀ g : G, g • (e.conj f) = e.conj f
  have hc (g : G) : e.conj (ρ.linHom ρ g f) = g • (e.conj f) := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [conjugate_apply, ← he]
    change e (ρ g (f (ρ g⁻¹ (e.symm (e x))))) =
      MonoidAlgebra.of K G g • e (f (e.symm (e (ρ g⁻¹ x))))
    rw [e.symm_apply_apply, e.symm_apply_apply, he g]
  exact forall_congr' fun g => by rw [← hc, e.conj.injective.eq_iff]

variable [Fintype G] {p : ℕ} [hp : Fact (Nat.Prime p)] [Module (ZMod p) V]

theorem prime (gp : IsPGroup p G) (ρ : Representation (ZMod p) G V)
    [FiniteDimensional (ZMod p) V] (he : EndoPermutation (ZMod p) (⊤ : Subgroup G) ρ.asModule)
    {d : G → ℕ}
    (h : ∀ g, Nat.card (Brauer (Subgroup.zpowers g) (End (ZMod p) ρ.asModule)) = p ^ d g) :
    ∑ g, d g = finrank (ZMod p) (fixed (ρ.linHom ρ)) * Nat.card G := by
  obtain ⟨m,hm,hs⟩ := centralizer gp he h
  obtain ⟨e⟩ := equiv ρ
  rw [Nat.card_congr (invariantEquiv (ZMod p) G ρ.asModule).toEquiv, ← Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hm
  rw [Nat.pow_right_injective hp.out.two_le hm]
  exact hs

end OrbitRank

end LieVertices

end
end CommutingLifts
