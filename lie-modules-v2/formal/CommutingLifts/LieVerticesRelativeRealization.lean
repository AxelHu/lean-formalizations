module
public import CommutingLifts.LieVerticesRelativeSlicing

/-!
# Embedding the homogeneous chambers into the author's affine flag complex
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry Primal Flags.Flat

namespace Affine

def view (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    FlagView (⊤ : Space K (K × V)) (toDual (standard K V).plane) (AffineSubspace K V) where
  tag := flat
  proper := by
    intro x hx
    refine ⟨bot_lt_iff_ne_bot.mpr ((flat x).nonempty_iff_ne_bot.mp (point x hx.2.2)),?_⟩
    apply lt_top_iff_ne_top.mpr
    intro he
    apply hx.1.not_ge
    rw [← detect (X := ⊥) (Y := x) (by simp),he]
    exact le_top
  faithful := by
    intro x y hx hy he
    exact le_antisymm ((detect hy.2.2).mp he.ge) ((detect hx.2.2).mp he.le)
  flip := by
    intro x y hx hy hxy
    exact lt_of_le_not_ge ((detect hy.2.2).mpr hxy.le)
      (fun hc => hxy.not_ge ((detect hx.2.2).mp hc))

variable (p : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

theorem flat_translate (u : V) (X : Space (ZMod p) (ZMod p × V)) :
    flat (((moves p V).move (parameter p V u)).perm X) =
      Shift.translate (ZMod p) u (flat X) := by
  ext y
  rw [Shift.mem_translate,mem_flat,mem_flat]
  let m := standard (ZMod p) V
  change (1,y) ∈ (ofDual X).map (m.tau le_rfl (parameter p V u)).toLinearMap ↔ _
  rw [Submodule.mem_map_equiv,m.tau_back]
  change ((1 : ZMod p) - (1 : ZMod p) • (0 : ZMod p), y - (1 : ZMod p) • u) ∈ ofDual X ↔ _
  rw [one_smul,one_smul,sub_zero]

theorem flag_degree (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    dim (toDual (standard (ZMod p) V).plane) +
      Flags.Flat.level (⊤ : AffineSubspace (ZMod p) V) =
      dim (⊤ : Space (ZMod p) (ZMod p × V)) + 1 := by
  rw [Flags.Flat.whole,dim_top,← (parameter p V).finrank_eq.symm]
  have := dim_add (standard (ZMod p) V).plane
  omega

end Affine

end
end CommutingLifts.LieVertices.Relative
