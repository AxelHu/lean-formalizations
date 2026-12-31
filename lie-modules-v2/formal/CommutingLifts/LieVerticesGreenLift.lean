module
public import CommutingLifts.LieVerticesGreenCellRotation

/-!
# A compatible extension of the fibre action gives all required right permutations.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction
namespace Green

variable {G X Y K : Type} [Group G] {P H : Subgroup G} [MulAction P Y] [MulAction H Y]
    (j : P ≤ H) (k : H ≤ NormGroup P) (agree : ∀ p : P, ∀ x : Y,
      Subgroup.inclusion j p • x = p • x)

namespace Cells

def lift (agree : ∀ p : P, ∀ x : Y, Subgroup.inclusion j p • x = p • x)
    (h : H) : Turn (Subgroup.inclusion k h) Y where
  τ := toPerm h
  compat p x := by
    change h • (p • x) = (P.normalizerMonoidHom (Subgroup.inclusion k h) p) • h • x
    rw [← agree,← agree,← mul_smul,← mul_smul]
    exact congrArg (· • x) (Subtype.ext (by
      change h.val * p.val = h.val * p.val * h.val⁻¹ * h.val
      rw [inv_mul_cancel_right]))

variable [Field K] [Fintype Y] [DecidableEq Y] (a : Box.System P K Y)
    (hD : ∀ (h : H) x y, a.d (h • x) (h • y) = a.d x y)
    {S : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]
    (e : a.H ≃ₗ[K] S) (χ : G →* K) (σ : Representation K H S)
    (ext : ∀ (p : P) (x : S), σ (Subgroup.inclusion j p) x = act K P S p x)
    (readH : ∀ h : H, read a.square e (cyclePerm (toPerm h) (hD h)) = χ h.val • σ h)

include agree ext readH in
theorem lift_restrict (p : P) :
    read a.square e (cyclePerm (toPerm p) (a.hd p)) = χ p.val • act K P S p := by
  have hτ : (toPerm (Subgroup.inclusion j p) : Equiv.Perm Y) = toPerm p :=
    Equiv.ext (agree p)
  have hs : σ (Subgroup.inclusion j p) = act K P S p := LinearMap.ext (ext p)
  have h := readH (Subgroup.inclusion j p)
  rw [hs] at h
  refine Eq.trans (congrArg (read a.square e) ?_) h
  apply Subtype.ext
  exact congrArg (perm K) hτ.symm

end Cells
end Green

end LieVertices

end
end CommutingLifts
