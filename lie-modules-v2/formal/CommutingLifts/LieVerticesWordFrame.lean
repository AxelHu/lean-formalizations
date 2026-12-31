module
public import CommutingLifts.LieVerticesWordDetect

/-!
# Ordered transversals and the normalizer of a fixed-point-free involution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open Dynkin Actual MonoidAlgebra Equiv

variable {K : Type} [Field K] {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n}


structure Frame (P : Subgroup (Sn n)) (z : Sn n) (m : ℕ) where
  pair : TwoTrace.Pair P z
  pos : 1 ≤ m
  e : (Letter m × Bool) ≃ Letter n
  flip : ∀ i b, z (e (i,b)) = e (i,!b)

namespace Frame

variable (F : Frame P z m)

def side (F : Frame P z m) (i : Letter m) := F.e (i,false)

def base (F : Frame P z m) := (standard m).map F.side

theorem in_base (i : Letter m) : F.e (i,false) ∈ F.base :=
  List.mem_map.mpr ⟨i,complete _,rfl⟩

theorem covers : (F.base ++ F.base.map z).Perm (standard n) := by
  have hd : F.base.Nodup := (distinct m).map
    (fun _ _ h => congrArg Prod.fst (F.e.injective h))
  have dis (x : Letter n) (hx : x ∈ F.base) (y : Letter n) (hy : y ∈ F.base.map z) : x ≠ y := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    change F.e (i,false) ≠ z (F.e (j,false))
    rw [F.flip]
    exact fun h => Bool.false_ne_true (congrArg Prod.snd (F.e.injective h))
  have h := List.nodup_append.mpr ⟨hd,hd.map z.injective,dis⟩
  apply (List.perm_ext_iff_of_nodup h (distinct n)).mpr
  intro a
  refine ⟨fun _ => complete _,fun _ => ?_⟩
  obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective a
  apply List.mem_append.mpr
  cases b with
  | false => exact Or.inl (F.in_base i)
  | true => exact Or.inr (List.mem_map.mpr ⟨_,F.in_base i,F.flip i false⟩)

include F in
theorem positive : 1 ≤ n := by
  have h := F.covers.length_eq
  rw [List.length_append,List.length_map,base,List.length_map,standard,standard,
    length_initial,length_initial] at h
  have := F.pos
  omega

def blocks (F : Frame P z m) : Sn m →* Sn n where
  toFun g := F.e.permCongr (g.prodCongr (Equiv.refl _))
  map_one' := by apply Equiv.ext; intro x; rw [permCongr_apply]; exact F.e.apply_symm_apply x
  map_mul' g h := by
    apply Equiv.ext
    intro x
    rw [Perm.mul_apply, permCongr_apply, permCongr_apply, permCongr_apply,
      F.e.symm_apply_apply]
    rfl

theorem on_blocks (g : Sn m) (i : Letter m) (b : Bool) :
    F.blocks g (F.e (i,b)) = F.e (g i,b) := by
  change F.e.permCongr _ _ = _
  rw [permCongr_apply, F.e.symm_apply_apply]
  rfl

include F in
theorem normalizes (g : Sn n) (h : g * z = z * g) : g ∈ NormGroup P := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  rw [F.pair.mem,F.pair.mem,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,← h,
    show (1 : Sn n) * g = g * 1 by rw [one_mul,mul_one],mul_right_inj,mul_right_inj]

theorem in_normalizer (g : Sn m) : F.blocks g ∈ NormGroup P := by
  apply F.normalizes
  apply Equiv.ext
  intro x
  obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective x
  rw [Perm.mul_apply,Perm.mul_apply,F.flip,F.on_blocks,F.on_blocks,F.flip]

def includeBlocks (F : Frame P z m) : Sn m →* Weyl P :=
  (toWeyl P).comp (F.blocks.codRestrict (NormGroup P) F.in_normalizer)

def trans (F : Frame P z m) (g : NormGroup P) := F.base.map g.val

theorem trans_injective : Function.Injective F.trans := by
  intro g h e
  have he (i : Letter m) : g.val (F.e (i,false)) = h.val (F.e (i,false)) :=
    List.map_inj_left.mp e _ (F.in_base _)
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective x
  cases b with
  | false => exact he _
  | true =>
    rw [← show z (F.e (i,false)) = F.e (i,true) from F.flip i false,
      ← Perm.mul_apply,← Perm.mul_apply,Involution.central F.pair g,Involution.central F.pair h,
      Perm.mul_apply,Perm.mul_apply,he]

end Frame

end Word

end LieVertices

end
end CommutingLifts
