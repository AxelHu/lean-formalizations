module
public import CommutingLifts.LieVerticesOrbitRankModular

/-!
# Centralizer dimensions agree across characteristics for common graded cells.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction MulAction Dade Norms Actual
namespace OrbitRank

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
    [DecidableEq X] {p : ℕ} [Fact p.Prime] {s : Subgroup G → ℤ}
    {a : Space G (ZMod p)} {c : Box.System G (ZMod p) X}

variable {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ G W)

theorem same_degree (b : Box.System G ℚ X) (e : W ≃ₗ[ℚ] b.H)
    (he : ∀ g v, b.rep g (e v) = e (ρ g v)) {n : ℤ} (hn : Concentrated b.w b.d n)
    (g : G) : (-1 : ℚ)^n * LinearMap.trace ℚ W (ρ g) =
      alt b.w (Subgroup.zpowers g) := by
  have h : e.conj (ρ g) = b.rep g := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    change e (ρ g (e.symm (e v))) = _
    rw [e.symm_apply_apply, he]
  rw [← LinearMap.trace_conj' _ e,h]
  exact Euler.euler_trace b hn g

variable [Fintype G] (gp : IsPGroup p G)
include gp

theorem balance [FiniteDimensional ℚ W]
    (ha : a.Models c) (hc : ∀ V, c.At V (s V))
    (tr : ∀ g, LinearMap.trace ℚ W (ρ g) * LinearMap.trace ℚ W (ρ g⁻¹) =
      (alt c.w (Subgroup.zpowers g)) ^ 2) :
    finrank (ZMod p) (fixed (a.ρ.linHom a.ρ)) = finrank ℚ (fixed (ρ.linHom ρ)) := by
  have ht := rational ρ
  simp_rw [tr] at ht
  rw [modular gp ha hc] at ht
  have nz : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos (α := G) |>.ne'
  exact_mod_cast mul_left_cancel₀ nz ht

theorem same_cells (ha : a.Models c) (hc : ∀ V, c.At V (s V))
    (b : Box.System G ℚ X) (hw : c.w = b.w) (e : W ≃ₗ[ℚ] b.H)
    (he : ∀ g v, b.rep g (e v) = e (ρ g v)) {n : ℤ} (hn : Concentrated b.w b.d n) :
    finrank (ZMod p) (fixed (a.ρ.linHom a.ρ)) = finrank ℚ (fixed (ρ.linHom ρ)) := by
  let : FiniteDimensional ℚ W := .of_injective e.toLinearMap e.injective
  apply balance ρ gp ha hc
  intro g
  have t := same_degree ρ b e he hn
  have z := t g⁻¹
  rw [Subgroup.zpowers_inv] at z
  rw [hw, ← t g]
  have heq : LinearMap.trace ℚ W (ρ g⁻¹) = LinearMap.trace ℚ W (ρ g) :=
    mul_left_cancel₀ (zpow_ne_zero n (by norm_num)) (z.trans (t g).symm)
  rw [heq, mul_pow, sign_square, one_mul, sq]

end OrbitRank

end LieVertices

end
end CommutingLifts
