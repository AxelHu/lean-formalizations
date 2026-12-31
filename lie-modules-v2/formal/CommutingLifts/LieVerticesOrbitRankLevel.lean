module
public import CommutingLifts.LieVerticesOrbitRankModels

/-!
# Local homology dimensions do not depend on the permutation model.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Cancellation Differential FlagAction Dade Actual MulAction
namespace OrbitRank

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
    {c : Box.System G K X} {d : Box.System G K Y}

def level (a : Box.System G K X) (P : Subgroup G) :=
  finrank K (Homology (lin (restriction P a.d)))

omit [DecidableEq X] [DecidableEq Y] in
theorem alt_sum (a : Box.System G K X) (b : Box.System G K Y) (P : Subgroup G) :
    alt (a.sum b).w P = alt a.w P + alt b.w P := by
  unfold alt
  rw [← Equiv.sum_comp (Box.pieces (X := X) (Y := Y) P)
    (fun i => (-1 : ℚ) ^ (a.sum b).w i.val), Fintype.sum_sum_type]
  rfl

theorem level_count {n : ℤ} {P : Subgroup G} [CharP K p] (gp : IsPGroup p P)
    (h : c.At P n) : alt c.w P = (-1 : ℚ)^n * level c P :=
  count c.step_at (restricted_square gp c.hd c.square) h

variable [Fintype G] {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    {ρ : Representation (ZMod p) G U} {s t : Subgroup G → ℤ}
    {a : Box.System G (ZMod p) X} {b : Box.System G (ZMod p) Y}

theorem brauer_level {P : Subgroup G} (gp : IsPGroup p P)
    (ha : Affords a ρ) (hc : ∀ V, a.At V (s V)) :
    Nat.card (Brauer P (End (ZMod p) ρ.asModule)) = p ^ (level a P)^2 := by
  obtain ⟨m⟩ := (ha.models.at_subgroup gp hc).1
  rw [size m.iso,(inner gp a.hd a.square).asModuleEquiv.finrank_eq,sq]
  rfl

theorem same_level {P : Subgroup G} (gp : IsPGroup p P)
    (ha : Affords a ρ) (hc : ∀ V, a.At V (s V))
    (hb : Affords b ρ) (hd : ∀ V, b.At V (t V)) :
    level a P = level b P := by
  have h := (brauer_level gp ha hc).symm.trans (brauer_level gp hb hd)
  exact (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0))
    (Nat.pow_right_injective hp.out.two_le h)

end OrbitRank

end LieVertices

end
end CommutingLifts
