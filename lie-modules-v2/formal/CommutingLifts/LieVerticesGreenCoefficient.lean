module
public import CommutingLifts.LieVerticesGreenFrameLabel
public import CommutingLifts.LieVerticesInducedCornerProjection

/-!
# Convolution coefficients of the explicit rank-one trace frame.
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

variable (b : Frame ρ) [DecidableEq G]

def coeff (d : G) : K := b.i (b.j (Pi.single d 1)) 1

theorem coeff_apply (d : G) : b.coeff d = b.f (ρ d b.v) := by
  rw [coeff,i_apply,inv_one,map_one,one_apply_eq_self,j_apply,
    sum_eq_single_of_mem d (mem_univ _) (fun g _ h => by rw [Pi.single_eq_of_ne h,zero_smul]),
    Pi.single_eq_same,one_smul]

theorem convolution (u : G → K) (x : G) :
    b.i (b.j u) x = ∑ d, b.coeff d * u (x*d) := by
  rw [i_apply,j_apply,map_sum,map_sum,← Equiv.sum_comp (Equiv.mulLeft x)
    (fun g => b.f (ρ x⁻¹ (u g • ρ g b.v)))]
  refine sum_congr rfl (fun d _ => ?_)
  change b.f (ρ x⁻¹ (u (x*d) • ρ (x*d) b.v)) = _
  rw [map_smul,map_smul,← mul_apply_eq_comp,← map_mul,
    inv_mul_cancel_left,smul_eq_mul,mul_comm,coeff_apply]

end Frame
end Green

end LieVertices

end
end CommutingLifts
