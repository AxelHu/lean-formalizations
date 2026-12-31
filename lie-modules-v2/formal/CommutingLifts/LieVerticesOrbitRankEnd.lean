module
public import CommutingLifts.LieVerticesOrbitRankBurnside
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Endomorphism ranks by counting the orbits of a permuted basis.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
namespace OrbitRank

variable {G M : Type} [Group G] [Fintype G] {p : ℕ} [hp : Fact (Nat.Prime p)]
    [AddCommGroup M] [Module (ZMod p) M] [Module (MonoidAlgebra (ZMod p) G) M]
    [IsScalarTower (ZMod p) (MonoidAlgebra (ZMod p) G) M]

theorem size {P : Subgroup G} {Y : Type} [AddCommGroup Y]
    [Module (ZMod p) Y] [Module.Finite (ZMod p) Y]
    (e : Brauer P (End (ZMod p) M) ≃+* End (ZMod p) Y) :
    Nat.card (Brauer P (End (ZMod p) M)) = p ^ (finrank (ZMod p) Y * finrank (ZMod p) Y) := by
  rw [Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_zmod, Module.finrank_linearMap]

theorem centralizer (gp : IsPGroup p G) (he : EndoPermutation (ZMod p) (⊤ : Subgroup G) M)
    {d : G → ℕ}
    (h : ∀ g, Nat.card (Brauer (Subgroup.zpowers g) (End (ZMod p) M)) = p ^ d g) :
    ∃ m : ℕ, Nat.card (End (MonoidAlgebra (ZMod p) G) M) = p ^ m ∧
      ∑ g, d g = m * Nat.card G := by
  obtain ⟨I, _, b, hb⟩ := he
  rw [Nat.card_congr (invariantEquiv (ZMod p) G M).toEquiv]
  apply burnside gp b (fun g i => hb ⟨g, Subgroup.mem_top _⟩ i) _ h
  intro g c v
  change act _ _ _ g * (c • v) * act _ _ _ g⁻¹ = c • (act _ _ _ g * v * act _ _ _ g⁻¹)
  rw [mul_smul_comm, smul_mul_assoc]

end OrbitRank

end LieVertices

end
end CommutingLifts
