module
public import CommutingLifts.LieVerticesOrbitRankTrace
public import CommutingLifts.LieVerticesOrbitRankEnd

/-!
# Rational centralizer ranks via the norm trace.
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

open Norms Actual FlagAction

theorem stable (ρ : Representation K G V) (f : End K V) :
    f ∈ fixed (ρ.linHom ρ) ↔ ∀ g x, f (ρ g x) = ρ g (f x) := by
  change (∀ g, ρ g * f * ρ g⁻¹ = f) ↔ _
  constructor
  · intro h g x
    have t := congrArg (fun u => u * ρ g) (h g)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at t
    exact DFunLike.congr_fun t.symm x
  · intro h g
    have t : f * ρ g = ρ g * f := LinearMap.ext (h g)
    rw [← t, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

variable [Fintype G]

theorem rational [Module ℚ V] (ρ : Representation ℚ G V) [FiniteDimensional ℚ V] :
    ∑ g : G, trace ℚ V (ρ g) * trace ℚ V (ρ g⁻¹) =
      (Nat.card G : ℚ) * (finrank ℚ (fixed (ρ.linHom ρ)) : ℚ) := by
  have he : range (ρ.linHom ρ).norm = fixed (ρ.linHom ρ) := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact Smith.norm_fixed _ _
    · intro v hv
      refine ⟨(Nat.card G : ℚ)⁻¹ • v, ?_⟩
      have ht : (ρ.linHom ρ).norm v = (Nat.card G : ℚ) • v := by
        rw [norm_apply]
        simp only [show ∀ g, (ρ.linHom ρ) g v = v from hv, sum_const, card_univ,
          Nat.cast_smul_eq_nsmul, Nat.card_eq_fintype_card]
      rw [map_smul, ht, inv_smul_smul₀ (by exact_mod_cast Nat.card_pos (α := G) |>.ne')]
  rw [← he, ← TraceRank.sum_trace]
  exact sum_congr rfl fun g _ => (trace_sandwich _ (ρ g) (ρ g⁻¹) (fun _ => rfl)).symm

end OrbitRank

end LieVertices

end
end CommutingLifts
