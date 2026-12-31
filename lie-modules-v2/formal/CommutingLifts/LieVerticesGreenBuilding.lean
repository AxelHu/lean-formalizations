module
public import CommutingLifts.LieVerticesGreenBuildingRank

/-!
# The actual coflag Steinberg module is regular on a Sylow subgroup.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
open _root_.CommutingLifts.LieVertices.Regular

variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

variable (S : Sylow p (MulAut P)) [Fintype (Weyl P)]

include grp s K S in
theorem upper_total (hn : 1 ≤ n) :
    ∃ w : W, (∑ i : S, upperAction K P i.val w) ≠ 0 := by
  let a : X := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨B⟩ := Grid.exists_grid s
  obtain ⟨w,hw⟩ := active_slot grp s K S B hn a
  refine ⟨w,fun hz => ?_⟩
  let : Nontrivial Z := Module.nontrivial_of_finrank_pos
    (by rw [lower_dimension K hn]; exact Nat.factorial_pos _)
  obtain ⟨z,hz'⟩ := exists_ne (0 : Z)
  apply hz'
  apply hw
  rw [map_zero,total_apply]
  let : Finite (Sections P X) := Nat.finite_of_card_ne_zero
    (by rw [section_card s hn];exact pow_ne_zero _ (ne_of_gt Nat.card_pos))
  let := Fintype.ofFinite (Sections P X)
  let b := Equiv.ofBijective _ (pair_bijective s B a S.toSubgroup)
  let k (j : Sections P X) : W →ₗ[K] Y :=
    (coordinates grp s K a).toLinearMap.comp
      ((LinearMap.single K _ j).comp (TensorProduct.mk K Z W z))
  let f (r : Sections P X × S) := k r.1 (upperAction K P r.2.val w)
  calc
    _ = ∑ u : unipotent s S, f (b u) := by
      refine sum_congr rfl (fun u _ => ?_)
      change act K (Weyl P) Y u.val _ = _
      rw [pin_action,(inside_mem s _ _).mp u.property |>.1,map_one]
      rfl
    _ = ∑ r, f r := b.sum_comp f
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero (fun j _ => ?_)
      change ∑ u : S, k j (upperAction K P u.val w) = 0
      rw [← map_sum,hz,map_zero]

include grp s K S in
theorem upper_regular (hn : 1 ≤ n) :
    ∃ w : W, Function.Bijective
      (expansion ((upperAction K P).comp S.toSubgroup.subtype)
        ((LinearMap.id : End K K).smulRight w)) := by
  obtain ⟨w,hw⟩ := upper_total grp s K S hn
  refine ⟨w,expansion_bijective _ _ S.isPGroup ?_ ?_⟩
  · have h (x : K) :
        total ((upperAction K P).comp S.toSubgroup.subtype)
          ((LinearMap.id : End K K).smulRight w) x =
          x • ∑ i : S, upperAction K P i.val w := by
      rw [total_apply,Finset.smul_sum]
      exact sum_congr rfl (fun i _ => (map_smul (upperAction K P i.val) x w))
    intro x y e
    rw [h,h] at e
    exact smul_left_injective K hw e
  · rw [upper_rank grp s K S hn,Module.finrank_self,mul_one]

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
