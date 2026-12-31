module
public import CommutingLifts.LieVerticesOrbitRankBrauer
public import CommutingLifts.LieVerticesEulerFixed
public import CommutingLifts.LieVerticesFlatSizes

/-!
# Invariant ranks from the cyclic Brauer quotients.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
namespace OrbitRank

variable {G X V : Type} [Group G] [Ring V] [MulSemiringAction G V]
    [Fintype G] [Fintype X] {p : ℕ} [hp : Fact (Nat.Prime p)] [Module (ZMod p) V]

theorem burnside (gp : IsPGroup p G)
    (b : Basis X (ZMod p) V)
    (perm : ∀ g : G, ∀ x, ∃ y, g • b x = b y)
    (scale : ∀ (g : G) (c : ZMod p) (v : V), g • (c • v) = c • (g • v))
    {d : G → ℕ}
    (h : ∀ g, Nat.card (Brauer (Subgroup.zpowers g) V) = p ^ d g) :
    ∃ m : ℕ, Nat.card (invariantRing G V) = p ^ m ∧
      ∑ g, d g = m * Nat.card G := by
  obtain ⟨a, act⟩ := realize b perm
  let := a
  refine ⟨Nat.card (Packet.Orb G X), ?_, ?_⟩
  · obtain ⟨e⟩ := orbits b act scale
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod]
  have hd (g : G) : d g = Fintype.card (fixedBy X g) := by
    obtain ⟨e⟩ := brauer b act scale (gp.to_subgroup (Subgroup.zpowers g))
    have he : fixedPoints (Subgroup.zpowers g) X ≃ fixedBy X g :=
      Equiv.subtypeEquivRight fun i => by
        rw [← Euler.fixes, inv_smul_eq_iff, eq_comm]
        rfl
    apply Nat.pow_right_injective hp.out.two_le
    change p ^ d g = p ^ _
    rw [← h g, Nat.card_congr e, Nat.card_fun, Nat.card_zmod,
      Nat.card_congr he, Nat.card_eq_fintype_card]
  simp_rw [hd]
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group G X,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end OrbitRank

end LieVertices

end
end CommutingLifts
