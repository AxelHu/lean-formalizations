module
public import CommutingLifts.LieVerticesFibreLabels

/-!
# The actual projection from the normalizer quotient onto the permutation of pairs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word.Frame

open Dynkin Actual Equiv

variable {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n} (F : Frame P z m)

def block (x : Letter n) : Letter m := (F.e.symm x).1

theorem block_at (i : Letter m) (b : Bool) : F.block (F.e (i,b)) = i := by
  rw [block,F.e.symm_apply_apply]

theorem block_flip (x : Letter n) : F.block (z x) = F.block x := by
  obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective x
  rw [F.flip,block_at,block_at]

def permute (g : NormGroup P) (i : Letter m) := F.block (g.val (F.side i))

theorem permute_block (g : NormGroup P) (x : Letter n) :
    F.permute g (F.block x) = F.block (g.val x) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective x
  rw [block_at]
  cases b with
  | false => rfl
  | true =>
    rw [← show z (F.e (i,false)) = F.e (i,true) from F.flip i false,← Perm.mul_apply,
      Involution.central F.pair g,Perm.mul_apply,block_flip]
    rfl

theorem permute_mul (g h : NormGroup P) (i : Letter m) :
    F.permute g (F.permute h i) = F.permute (g*h) i :=
  F.permute_block g _

theorem permute_one (i : Letter m) : F.permute 1 i = i := F.block_at _ _

def orbitAction : NormGroup P →* Sn m where
  toFun g := ⟨F.permute g,F.permute g⁻¹,
    fun i => by rw [permute_mul,inv_mul_cancel,permute_one],
    fun i => by rw [permute_mul,mul_inv_cancel,permute_one]⟩
  map_one' := Equiv.ext F.permute_one
  map_mul' g h := Equiv.ext fun i => (F.permute_mul g h i).symm

theorem trivial_on_P : P.subgroupOf (NormGroup P) ≤ F.orbitAction.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro i
  change F.block (g.val (F.e (i,false))) = i
  rcases (F.pair.mem _).mp (Subgroup.mem_subgroupOf.mp hg) with he|he
  · rw [he,Perm.one_apply,block_at]
  · rw [he,block_flip,block_at]

def quotient : Fibre.Section (Weyl P) (Sn m) where
  pr := QuotientGroup.lift _ F.orbitAction F.trivial_on_P
  inc := F.includeBlocks
  split g := by
    apply Equiv.ext
    intro i
    change F.block (F.blocks g (F.e (i,false))) = g i
    rw [on_blocks,block_at]

theorem const_on_pairs (g : NormGroup P) (hg : F.quotient.pr (toWeyl P g) = 1)
    (x : Letter n) : F.block (g.val x) = F.block x := by
  rw [← permute_block]
  exact DFunLike.congr_fun (show F.orbitAction g = 1 from hg) (F.block x)

theorem equal_block {x y : Letter n} (h : F.block y = F.block x) :
    y = x ∨ y = z x := by
  obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective x
  obtain ⟨⟨j,c⟩,rfl⟩ := F.e.surjective y
  rw [block_at,block_at] at h
  subst j
  rw [F.flip]
  cases b <;> cases c <;> simp

theorem kernel_square (g : Weyl P) (hg : F.quotient.pr g = 1) : g * g = 1 := by
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective g
  have hr : r*r = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change r.val (r.val x) = x
    rcases F.equal_block (F.const_on_pairs r hg x) with he|he
    · rw [he,he]
    · rw [he,← Perm.mul_apply,Involution.central F.pair r,Perm.mul_apply,he,
        ← Perm.mul_apply,F.pair.sq,Perm.one_apply]
  exact (map_mul (toWeyl P) r r).symm.trans
    ((congrArg (toWeyl P) hr).trans (map_one (toWeyl P)))

theorem elementary : F.quotient.Elementary 2 := by
  have hi (a : F.quotient.pr.ker) : a.val⁻¹ = a.val :=
    inv_eq_of_mul_eq_one_right (F.kernel_square _ a.property)
  refine ⟨?_,fun a => (pow_two _).trans (F.kernel_square a.val a.property)⟩
  intro a b
  have h := hi (a*b)
  rw [Subgroup.coe_mul,mul_inv_rev,hi a,hi b] at h
  exact h.symm

theorem generator_eq (K : Type) [Field K] :
    F.quotient.up K (omegaElement K m) = F.generator K := rfl

end Word.Frame

end LieVertices

end
end CommutingLifts
