module
public import CommutingLifts.LieVerticesVerticalFixed

/-!
# A fixed-vector proof that a group-ring kernel detects units
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Fibre
namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

/-- Left invariance under a normal subgroup also implies right invariance in
    the regular representation. -/
theorem right_invariant {v : A} (hf : ∀ a : s.pr.ker, of K G a.val * v = v)
    (b : G) (hb : s.pr b = 1) : v * of K G b = v := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  let a : s.pr.ker := ⟨g*b*g⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_mul,hb,map_inv,mul_one,mul_inv_cancel]⟩
  have he := congrArg (fun r : A => r.coeff g) (hf a)
  rw [of_apply,coeff_single_mul_apply,one_mul] at he
  have eq : a.val⁻¹ * g = g*b⁻¹ := by
    change (g*b*g⁻¹)⁻¹ * g = _
    rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
  rw [of_apply,coeff_mul_single_apply,mul_one]
  rwa [eq] at he

theorem fixed_product {v : A} (hf : ∀ a : s.pr.ker, of K G a.val * v = v)
    (a : A) : v * a = v * s.up K (s.down K a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [s.down_of,s.up_of]
    have h : s.pr (g * (s.inc (s.pr g))⁻¹) = 1 := by
      rw [map_mul,map_inv,s.split,mul_inv_cancel]
    have he := s.right_invariant hf _ h
    rw [map_mul,← mul_assoc] at he
    exact (calc
      v * of K G g = v * of K G g * of K G (s.inc (s.pr g))⁻¹ * of K G (s.inc (s.pr g)) := by
        rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
      _ = _ := by rw [he])
  | add a b ha hb => rw [map_add,map_add,mul_add,mul_add,← ha,← hb]
  | smul r a h => rw [map_smul,map_smul,mul_smul_comm,mul_smul_comm,h]

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (h : s.Elementary p)

include h in
theorem no_right_fixed (a v : A) (ha : s.down K a = 0) (hv : v*a=v) : v=0 := by
  by_contra hne
  let I := LinearMap.ker (LinearMap.mulRight A (a - 1))
  have hi : v ∈ I := by
    change v * (a - 1) = 0
    rw [mul_sub,hv,mul_one,sub_self]
  obtain ⟨w,hw,hw0,hf⟩ := s.fixed_nonzero h I ⟨v,hi⟩ hne
  change w * (a - 1) = 0 at hw
  rw [mul_sub,s.fixed_product hf,ha,map_zero,mul_zero,mul_one,zero_sub,neg_eq_zero] at hw
  exact hw0 hw

include h in
theorem no_left_fixed (a v : A) (ha : s.down K a = 0) (hv : a*v=v) : v=0 := by
  let : FiniteDimensional K A := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  have hin : Function.Injective (LinearMap.mulRight K (1-a)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x*(1-a) = 0 at hx
    rw [mul_sub,mul_one,sub_eq_zero] at hx
    exact s.no_right_fixed h a x ha hx.symm
  obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective hin 1
  change b*(1-a) = 1 at hb
  calc
    v = b*(1-a)*v := by rw [hb, one_mul]
    _ = 0 := by rw [mul_assoc,sub_mul,one_mul,hv,sub_self,mul_zero]

end Section
end Fibre

end LieVertices

end
end CommutingLifts
