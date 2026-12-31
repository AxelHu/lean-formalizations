module
public import CommutingLifts.LieVerticesWeylPreimage

/-!
# Passing equivariant sums to the normalizer quotient on fixed indices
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

variable {P : Subgroup G} [Fintype G] (U : Subgroup (Weyl P))
    [MulAction G X] [Fintype X] {w : X → A} (hw : Family (pre U) w)

/-- The Brauer image of a sum indexed by a group set can be read on the fixed set. -/
theorem br_kept (x : invariantRing P A) (eq : ∑ i, w i = x.val) :
    br P x = ∑ i : fixedPoints P X, br P (kept U hw i) := by
  let f (i : X) := if i ∈ fixedPoints P X then 0 else w i
  have h : Small P (x - ∑ i : fixedPoints P X, kept U hw i).val := by
    refine ⟨X,inferInstance,inferInstance,f,?_,fun i hi => ite_eq_left hi,?_⟩
    · intro g i
      by_cases hi : i ∈ fixedPoints P X
      · rw [hi g]
        simp only [f,ite_eq_left hi,smul_zero]
      · have hj : g • i ∉ fixedPoints P X := by
          intro hj
          have he : i = g • i := by simpa using hj g⁻¹
          exact hi (he.symm ▸ hj)
        simp only [f,ite_eq_right hi,ite_eq_right hj,smaller U hw g i]
    · change ∑ i, f i = x.val - (∑ i : fixedPoints P X, kept U hw i).val
      rw [← eq,← Fintype.sum_subtype_add_sum_subtype (· ∈ fixedPoints P X) f,
        ← Fintype.sum_subtype_add_sum_subtype (· ∈ fixedPoints P X) w]
      have hval : (∑ i : fixedPoints P X, kept U hw i).val =
          ∑ i : fixedPoints P X, w i.val :=
        map_sum (invariantRing P A).subtype (kept U hw) univ
      rw [hval]
      have hz (q : fixedPoints P X) : f q.val = 0 := ite_eq_left q.property
      have hm (q : {q : X // q ∉ fixedPoints P X}) :
          f q.val = w q.val := ite_eq_right q.property
      simp only [hz,hm,sum_const_zero,zero_add,add_sub_cancel_left]
  have t := br_zero.mpr h
  rwa [map_sub,map_sum,sub_eq_zero] at t

variable {C : Type} [Ring C] [MulSemiringAction (Weyl P) C]
    (φ : Brauer P A →+* C)
    (hφ : ∀ (g : NormGroup P) z, φ (normalAct g z) = toWeyl P g • φ z)

attribute [local instance] familyAction

omit [Fintype X] in
include hφ in
theorem equivariant :
    Family U (fun i : fixedPoints P X => φ (br P (kept U hw i))) := by
  intro r i
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective r.val
  have eq : toWeyl P g = r.val := hg
  let v : U := ⟨toWeyl P g,eq.symm ▸ r.property⟩
  rw [← show v = r from Subtype.ext eq]
  change φ (br P (kept U hw (v • i))) = toWeyl P g • φ (br P (kept U hw i))
  rw [← hφ]
  exact congrArg (fun t => φ (br P t)) (Subtype.ext (hw (⟨_,up U g v.property⟩ : pre U) i.val))

omit [Fintype G] [Fintype X] in
theorem fixed_kept (i : fixedPoints P X) (hi : i ∈ fixedPoints U (fixedPoints P X)) :
    i.val ∈ fixedPoints (pre U) X := by
  rintro ⟨x,g,hg,rfl⟩
  exact congrArg Subtype.val (hi (⟨toWeyl P g,hg⟩ : U))

omit [Fintype G] [Fintype X] in
include hw in
theorem stabilized (i : fixedPoints P X) (g : pre ((stabilizer U i).map U.subtype)) :
    g.val • w i.val = w i.val := by
  obtain ⟨u,hu,h⟩ := g.property
  obtain ⟨r,hr,er⟩ : ∃ a, a ∈ stabilizer U i ∧ U.subtype a = toWeyl P u := hu
  have e : u.val • i.val = i.val := by
    have he : r.val • i = i := mem_stabilizer_iff.mp hr
    rw [show r.val = toWeyl P u from er] at he
    exact congrArg Subtype.val he
  have hu' : toWeyl P u ∈ U := er ▸ r.property
  rw [← h]
  exact (hw (⟨_,up U u hu'⟩ : pre U) _).symm.trans (congrArg w e)

end Beyond

end LieVertices

end
end CommutingLifts
