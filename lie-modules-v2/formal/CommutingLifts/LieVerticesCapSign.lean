module
public import CommutingLifts.LieVerticesBoxCap
public import CommutingLifts.LieVerticesLieFlags

/-!
# The sign twist disappears on every p-subgroup in the defining characteristic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual Dynkin
open Flags Flags.Symmetry
open scoped Flags.Partition

namespace Source
variable (K : Type) [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
  {P : Subgroup (Sn n)} (gp : IsPGroup p P)

include gp in
theorem no_sign (g : P) : Partition.Path.twist K g.val = 1 := by
  obtain ⟨j,hj⟩ := gp g
  apply sub_eq_zero.mp
  by_contra ne
  apply pow_ne_zero (p^j) ne
  have hv : g.val^(p^j) = 1 :=
    (Subgroup.coe_pow P g (p^j)).symm.trans (congrArg Subtype.val hj)
  rw [sub_pow_char_pow,Partition.Path.twist,← Int.cast_pow,← Units.val_pow_eq_pow_val,
    ← map_pow,hv,map_one,Units.val_one,Int.cast_one,one_pow,sub_self]

omit [Fact p.Prime] [CharP K p] in
theorem equiv_apply {G V : Type} [Group G] [AddCommGroup V] [Module K V]
    (r : Representation K G V) (g : G) (x : r.asModule) :
    r.asModuleEquiv (MonoidAlgebra.of K G g • x) = r g (r.asModuleEquiv x) := by
  have h := r.asModuleEquiv_symm_map_rho g (r.asModuleEquiv x)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← h,LinearEquiv.apply_symm_apply]

include gp in
theorem realized (hn : 1 ≤ n) :
    Nonempty (Restriction K P (lie K n) (part P (Letter n) K)) := by
  let : Nonempty (Letter n) := ⟨⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩⟩
  let a := up P (Setoid (Letter n)) K
  refine ⟨a.rep.asModuleEquiv.trans (Partition.Path.dynkin K hn),?_⟩
  intro g x
  have he := Partition.Path.twist_action K hn g.val (a.rep.asModuleEquiv x)
  rw [no_sign K gp,one_smul] at he
  exact (congrArg (Partition.Path.dynkin K hn) (equiv_apply K a.rep g x)).trans he

end Source

end LieVertices

end
end CommutingLifts
