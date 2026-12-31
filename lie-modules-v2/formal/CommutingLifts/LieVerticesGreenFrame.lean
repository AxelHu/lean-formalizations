module
public import CommutingLifts.LieVerticesFreeExpansion
public import CommutingLifts.LieVerticesStageTrace

/-!
# A rank-one trace certificate for a split copy inside the regular representation.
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

structure Frame (ρ : Representation K G V) where
  v : V
  f : Dual K V
  full : ∀ x, ∑ g : G, f (ρ g⁻¹ x) • ρ g v = x

namespace Frame

variable (b : Frame ρ)

def i : V →ₗ[K] (G → K) := LinearMap.pi fun g => b.f.comp (ρ g⁻¹)

def j : (G → K) →ₗ[K] V :=
  Regular.expansion ρ ((LinearMap.id : End K K).smulRight b.v)

theorem i_apply (v : V) (g : G) : b.i v g = b.f (ρ g⁻¹ v) := rfl

theorem move_i (g : G) (v : V) (x : G) : b.i (ρ g v) x = b.i v (g⁻¹ * x) := by
  rw [i_apply,i_apply,mul_inv_rev,inv_inv,map_mul]
  rfl

theorem move_j (g : G) (w : G → K) : b.j (fun x => w (g⁻¹ * x)) = ρ g (b.j w) :=
  Regular.intertwine ρ _ g w

theorem j_apply (w : G → K) : b.j w = ∑ x : G, w x • ρ x b.v := by
  rw [j,Regular.expansion_apply]
  exact sum_congr rfl (fun g _ => map_smul (ρ g) (w g) b.v)

theorem split (v : V) : b.j (b.i v) = v := by rw [j_apply]; exact b.full v

def ofRegular (v : V)
    (h : Function.Bijective (Regular.expansion ρ ((LinearMap.id : End K K).smulRight v))) :
    Frame ρ :=
  let e := LinearEquiv.ofBijective _ h
  { v := v
    f := (LinearMap.proj (1 : G)).comp e.symm.toLinearMap
    full := by
      intro x
      have h₁ : ∀ g : G, e.symm (ρ g⁻¹ x) 1 = e.symm x g := by
        intro g
        have eq : e.symm (ρ g⁻¹ x) = Regular.translate K G K g⁻¹ (e.symm x) := by
          apply e.injective
          rw [e.apply_symm_apply]
          exact (Regular.intertwine ρ _ g⁻¹ (e.symm x)).trans
            (congrArg (ρ g⁻¹) (e.apply_symm_apply x)) |>.symm
        rw [eq]
        change e.symm x ((g⁻¹)⁻¹ * 1) = _
        rw [inv_inv,mul_one]
      calc
        _ = e (e.symm x) := by
          change _ = Regular.expansion ρ _ _
          rw [Regular.expansion_apply]
          refine sum_congr rfl (fun g _ => ?_)
          change e.symm (ρ g⁻¹ x) 1 • ρ g v = ρ g (e.symm x g • v)
          rw [h₁,map_smul]
        _ = x := e.apply_symm_apply x }

end Frame
end Green

end LieVertices

end
end CommutingLifts
