module
public import CommutingLifts.LieVerticesWordInduced

/-!
# The reflected cut has exactly the image of the induced Dynkin ideal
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

namespace Frame

variable (F : Frame P z m)


open Involution Submodule

def root (F : Frame P z m) : Letter m := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,F.pos⟩⟩

theorem pairAt (F : Frame P z m) :
    Exchange z (F.e (F.root,false)) (F.e (F.root,true)) where
  first := F.flip _ _
  second := F.flip _ _
  square := F.pair.sq
  ne := fun h => Bool.false_ne_true (congrArg Prod.snd (F.e.injective h))

def record (K : Type) [Field K] (z : Sn n) :
    LinearMap.ker (delta K (lie K n) z) →ₗ[K] (List (Letter n) → K) :=
  (observe z).comp (LinearMap.ker (delta K (lie K n) z)).subtype

def model (K : Type) [Field K] (F : Frame P z m) :
    F.target K →ₗ[K] (List (Letter n) → K) :=
  value.comp (F.includeTarget K)

theorem faithful_model : Function.Injective (F.model K) :=
  value_faithful.comp F.include_faithful

variable [CharP K 2]

theorem fixed_image (i : Fork (F.e (F.root,false)) (F.e (F.root,true)))
    (hi : F.pairAt.turn i = i) :
    diagonal z (i.vec K) ∈ LinearMap.range (F.model K) := by
  have hp : ((F.e (F.root,false) :: i.x) ++ (F.e (F.root,false) :: i.x).map z).Perm
      (standard n) := by
    rw [List.map_cons,F.pairAt.first,← (F.pairAt.fixed i).mp hi]
    exact i.all
  obtain ⟨g,hg⟩ := F.trans_onto hp
  refine ⟨F.cyclic K g,?_⟩
  change value (F.includeTarget K (F.cyclic K g)) = _
  rw [F.on_cyclic,hg,F.pairAt.diag_fixed hi,List.map_cons,F.pairAt.first,
    ← (F.pairAt.fixed i).mp hi]

theorem from_fixed (x : LinearMap.ker (delta K (lie K n) z)) :
    record K z x ∈ LinearMap.range (F.model K) := by
  obtain ⟨f,v,hv⟩ := F.pairAt.fixed_sum F.positive ((fixed_iff _).mp x.property)
  change diagonal z (readLie K n x.val) ∈ _
  rw [hv,map_add,kills F.positive F.pair.sq,add_zero,map_sum]
  apply sum_mem
  intro i hi
  rw [map_smul]
  exact smul_mem _ _ (F.fixed_image i (mem_filter.mp hi).2)

theorem paired_fixed (w : List (Letter n)) (h : z*z = 1) :
    subst z (paired K z w) = paired K z w := by
  rw [paired,bracket,map_sub,map_mul,map_mul,subst_comb,subst_comb,map_twice h]
  exact (neg_sub _ _).symm.trans (neg_same _)

theorem cyclic_image (g : NormGroup P) :
    F.model K (F.cyclic K g) ∈ LinearMap.range (record K z) := by
  have hn : F.trans g ≠ [] := by
    intro he
    have hl := (F.trans_full g).length_eq
    rw [he,standard,length_initial] at hl
    have hp := F.positive
    simp at hl
    omega
  obtain ⟨x,hx⟩ := has_bracket (K := K) F.positive _ _ hn (F.trans_full g)
  change readLie K n x = paired K z (F.trans g) at hx
  have hf : x ∈ LinearMap.ker (delta K _ z) := by
    rw [fixed_iff]
    apply faithful
    rw [read_action,hx,paired_fixed _ F.pair.sq]
  refine ⟨⟨x,hf⟩, ?_⟩
  change diagonal z (readLie K n x) = value (F.includeTarget K (F.cyclic K g))
  rw [hx,diagonal_pair F.pair.sq,F.on_cyclic]

theorem image : LinearMap.range (record K z) = LinearMap.range (F.model K) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact F.from_fixed x
  · rintro _ ⟨y,rfl⟩
    exact F.span_cyclic (S := (LinearMap.range (record K z)).comap value) F.cyclic_image y

end Frame

end Word

end LieVertices

end
end CommutingLifts
