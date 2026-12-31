module
public import CommutingLifts.LieVerticesWordFrame

/-!
# The transitive action on all ordered choices of one element of each pair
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


theorem trans_mul (g h : NormGroup P) :
    F.trans (g*h) = (F.trans h).map g.val := by
  rw [trans,trans,List.map_map];rfl

theorem trans_full (g : NormGroup P) :
    (F.trans g ++ (F.trans g).map z).Perm (standard n) := by
  have he := (F.covers.map g.val).trans (list_perm g.val)
  rw [List.map_append,List.map_map] at he
  rw [trans,List.map_map]
  have h : g.val ∘ z = z ∘ g.val :=
    congrArg DFunLike.coe (Involution.central F.pair g)
  rw [h] at he
  exact he

theorem trans_onto {v : List (Letter n)} (hv : (v ++ v.map z).Perm (standard n)) :
    ∃ g, F.trans g = v := by
  obtain ⟨p,hp⟩ := realize F.covers
  obtain ⟨q,hq⟩ := realize hv
  let g := q*p⁻¹
  have he : (F.base ++ F.base.map z).map g = v ++ v.map z := by
    rw [← hp, ← hq,List.map_map]
    have h : g ∘ p = ⇑q := by
      change ⇑(q*p⁻¹*p) = _
      rw [inv_mul_cancel_right]
    rw [h]
  rw [List.map_append] at he
  have len : (F.base.map g).length = v.length := by
    have h := congrArg List.length he
    simp only [List.length_append,List.length_map] at h ⊢
    omega
  obtain ⟨first,second⟩ := List.append_inj he len
  have hc (i : Letter m) :
      g (z (F.e (i,false))) = z (g (F.e (i,false))) := by
    rw [← first,List.map_map,List.map_map] at second
    exact List.map_inj_left.mp second _ (F.in_base i)
  have comm : g * z = z * g := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨i,b⟩,rfl⟩ := F.e.surjective x
    rw [Perm.mul_apply,Perm.mul_apply]
    cases b with
    | false => exact hc i
    | true =>
      have h := hc i
      rw [F.flip] at h
      rw [F.flip]
      change g (F.e (i,false)) = z (g (F.e (i,!false)))
      rw [h,← Perm.mul_apply,F.pair.sq];rfl
  exact ⟨⟨g,F.normalizes g comm⟩,first⟩

def other (F : Frame P z m) : NormGroup P := ⟨z,F.normalizes z rfl⟩

theorem trans_other (g : NormGroup P) :
    F.trans (F.other*g) = (F.trans g).map z := F.trans_mul _ _

theorem sides_ne (g : NormGroup P) :
    F.trans g ≠ (F.trans g).map z := by
  intro he
  have h := F.trans_injective (he.trans (F.trans_other g).symm)
  exact F.pair.ne (congrArg Subtype.val (mul_right_cancel (h.symm.trans (one_mul g).symm)))

theorem quotient_sides (g h : NormGroup P) :
    toWeyl P g = toWeyl P h ↔ F.trans h = F.trans g ∨ F.trans h = (F.trans g).map z := by
  constructor
  · intro e
    have hm : g.val⁻¹ * h.val ∈ P :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp e)
    rcases (F.pair.mem _).mp hm with he|he
    · exact Or.inl (congrArg F.trans (Subtype.ext (inv_mul_eq_one.mp he).symm))
    · right
      rw [← F.trans_other]
      apply congrArg F.trans
      apply Subtype.ext
      change h.val = z * g.val
      rw [← Involution.central F.pair g]
      exact (inv_mul_eq_iff_eq_mul.mp he)
  · rintro (e|e)
    · exact congrArg (toWeyl P) (F.trans_injective e).symm
    · rw [F.trans_injective (e.trans (F.trans_other g).symm),map_mul]
      have he : toWeyl P F.other = 1 := (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_subgroupOf.mpr ((F.pair.mem z).mpr (Or.inr rfl)))
      rw [he,one_mul]

end Frame

end Word

end LieVertices

end
end CommutingLifts
