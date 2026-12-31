module
public import CommutingLifts.LieVerticesOrbitNorm
public import CommutingLifts.LieVerticesWeylAction

/-!
# Preimages of Weyl subgroups and the family on fixed indices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Beyond
variable {G W X A B : Type} [Group G] [Group W] [Ring A] [MulSemiringAction G A]
    [Ring B] [MulSemiringAction W B]

variable {P : Subgroup G} (U : Subgroup (Weyl P))

def pre (U : Subgroup (Weyl P)) : Subgroup G :=
  (U.comap (toWeyl P)).map (NormGroup P).subtype

theorem up (g : NormGroup P) (h : toWeyl P g ∈ U) : g.val ∈ pre U :=
  ⟨g,h,rfl⟩

theorem in_base (g : NormGroup P) : toWeyl P g = 1 ↔ g.val ∈ P :=
  QuotientGroup.eq_one_iff g

theorem base : P ≤ pre U := by
  intro g hg
  let t : NormGroup P := ⟨g,Subgroup.le_normalizer hg⟩
  exact up U t ((in_base t).mpr hg |>.symm ▸ U.one_mem)

theorem above (h : U ≠ ⊥) : P < pre U := by
  refine lt_of_le_not_ge (base U) ?_
  intro e
  apply h
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective g
  exact (in_base u).mpr (e (up U u hg))

theorem pre_pgroup {p : ℕ} (hp : IsPGroup p P) (hu : IsPGroup p U) :
    IsPGroup p (pre U) := by
  intro x
  obtain ⟨g,hg,he⟩ := x.property
  obtain ⟨m,hm⟩ := hu (⟨toWeyl P g,hg⟩ : U)
  have hj : toWeyl P (g ^ p^m) = 1 := (map_pow _ _ _).trans (congrArg Subtype.val hm)
  obtain ⟨n,hn⟩ := hp (⟨_,(in_base _).mp hj⟩ : P)
  refine ⟨m+n,Subtype.ext ?_⟩
  change x.val ^ p^(m+n) = 1
  rw [pow_add,pow_mul,← he]
  exact congrArg Subtype.val hn

open FlagAction

@[instance_reducible] def familyAction (P : Subgroup G) (X : Type) [MulAction G X] :
    MulAction (Weyl P) (fixedPoints P X) := MulAction.compHom _ (weylHom P X)

variable [MulAction G X] {w : X → A} (hw : Family (pre U) w)

include hw in
theorem smaller : Family P w :=
  fun g x => hw (⟨_,base U g.property⟩ : pre U) x

def kept (hw : Family (pre U) w) (x : fixedPoints P X) : invariantRing P A :=
  ⟨w x.val,fun g => ((smaller U hw) g x.val).symm.trans (congrArg w (x.property g))⟩

end Beyond

end LieVertices

end
end CommutingLifts
