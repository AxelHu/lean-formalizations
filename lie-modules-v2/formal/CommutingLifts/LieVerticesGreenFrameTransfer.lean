module
public import CommutingLifts.LieVerticesGreenFrame

/-!
# Transfer of a rank-one trace from a subgroup of invertible index.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
open scoped TensorProduct
namespace Green

variable {K G V L T : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [Group L] [AddCommGroup T] [Module K T] [Fintype G]
    {ρ : Representation K G V}

namespace Frame

open Actual

def transfer (U : Subgroup G) (h : (U.index : K) ≠ 0) (b : Frame (ρ.comp U.subtype)) :
    Frame ρ where
  v := b.v
  f := (U.index : K)⁻¹ • b.f
  full x := by
    simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
    rw [Norms.sum_cosets U]
    have step (r : G) : (∑ u : U, b.f (ρ (r * u.val)⁻¹ x) • ρ (r * u.val) b.v) = x := by
      calc
        _ = ρ r (∑ u : U, b.f (ρ u.val⁻¹ (ρ r⁻¹ x)) • ρ u.val b.v) := by
          rw [map_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [mul_inv_rev,map_mul,map_mul,map_smul]
          rfl
        _ = ρ r (ρ r⁻¹ x) := congrArg (ρ r) (b.full (ρ r⁻¹ x))
        _ = x := by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]; rfl
    simp only [step,sum_const,card_univ,← Nat.cast_smul_eq_nsmul K,
      ← Nat.card_eq_fintype_card,← Subgroup.index_eq_card]
    exact inv_smul_smul₀ h x

def reindex [Fintype L] (e : L ≃* G) (b : Frame ρ) :
    Frame (ρ.comp e.toMonoidHom) where
  v := b.v
  f := b.f
  full x := by
    change ∑ l : L, b.f (ρ (e l⁻¹) x) • ρ (e l) b.v = x
    simp only [map_inv]
    exact (e.toEquiv.sum_comp (fun g => b.f (ρ g⁻¹ x) • ρ g b.v)).trans (b.full x)

end Frame
end Green

end LieVertices

end
end CommutingLifts
