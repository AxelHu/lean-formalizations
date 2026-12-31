module
public import CommutingLifts.LieVerticesGreenChart

/-!
# The two signed coordinate maps commute with left translations.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Equiv Actual
namespace Green

variable {G I D V K : Type} [Group G] [Group D] [Field K] [AddCommGroup V] [Module K V]

namespace Chart
variable (c : Chart G I D) {ρ : Representation K D V} (χ : D →* K)
    [Fintype D] (b : Frame ρ)

variable (hs : ∀ d, χ d * χ d = 1)

include hs in
theorem send_move (g : G) (x : I → V) (w : G) :
    c.send χ b (c.move χ ρ g x) w = c.send χ b x (g⁻¹*w) := by
  have inv : χ (c.pr g)⁻¹ = χ (c.pr g) := by
    calc
      _ = χ (c.pr g)⁻¹ * (χ (c.pr g) * χ (c.pr g)) := by rw [hs,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [send_apply,send_apply,move_apply,map_smul,Pi.smul_apply,smul_eq_mul,b.move_i,
    c.left,map_mul,map_inv c.pr,map_mul,inv]
  ac_rfl

theorem read_move (g : G) (f : G → K) :
    c.read χ b (fun w => f (g⁻¹*w)) = c.move χ ρ g (c.read χ b f) := by
  funext i
  rw [read_apply,move_apply,read_apply,← b.move_j,← map_smul]
  apply congrArg b.j
  funext d
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,← map_mul,mul_inv_cancel_left]
  have he := c.back_move g⁻¹ i d
  rw [map_inv c.pr] at he
  rw [he]

include hs in
theorem read_send (x : I → V) : c.read χ b (c.send χ b x) = x := by
  funext i
  rw [read_apply]
  refine Eq.trans (congrArg b.j ?_) (b.split (x i))
  funext d
  rw [send_apply,c.back,c.e.apply_symm_apply,← mul_assoc,hs,one_mul]

include hs in
theorem send_read [DecidableEq D] (f : G → K) (w : G) :
    c.send χ b (c.read χ b f) w =
      ∑ d : D, b.coeff d * (χ d * f (w * c.inc d)) := by
  rw [send_apply,read_apply,b.convolution,Finset.mul_sum]
  refine sum_congr rfl (fun d _ => ?_)
  have he : c.e.symm ((c.e w).1,c.pr w * d) = w * c.inc d := by
    apply c.e.injective
    rw [c.e.apply_symm_apply,c.right,c.at_pr]
  rw [he,map_mul]
  calc
    _ = (χ (c.pr w) * χ (c.pr w)) * (b.coeff d * (χ d * f (w * c.inc d))) := by ac_rfl
    _ = _ := by rw [hs,one_mul]

end Chart
end Green

end LieVertices

end
end CommutingLifts
