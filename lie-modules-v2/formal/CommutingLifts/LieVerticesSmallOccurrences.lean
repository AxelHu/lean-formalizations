module

public import CommutingLifts.LieVerticesSmallTrace
public import CommutingLifts.LieVerticesProjective

/-!
# Occurrences in a complete primitive decomposition

For a left ideal, the existence of a projective occurrence in
any complete decomposition is equivalent to a nonzero projective
direct summand of the actual ideal. If the ideal is projective,
one projective occurrence means precisely indecomposability.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Submodule Module

section Ideal

variable {A U : Type} [Ring A] [AddCommGroup U] [Module A U]
    {I : Submodule A A}

theorem has_projective_of_retract (s : Retract A I U) (hu : Nontrivial U)
    (hp : Projective A U) : HasProjective I := by
  let f := I.subtype.comp s.i
  let J := f.range
  have hj : J ≤ I := by
    rintro _ ⟨x,rfl⟩
    exact (s.i x).property
  let t := s.r.comp (inclusion hj)
  have hh : f.rangeRestrict.comp t = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change f (s.r (s.i x)) = f x
    rw [s.left]
  have ht : Nontrivial J := by
    obtain ⟨u,v,h⟩ : ∃ u v : U, u ≠ v := exists_pair_ne _
    refine ⟨f.rangeRestrict u,f.rangeRestrict v,fun he => h ?_⟩
    have he' : f u = f v := congrArg (fun y : J => y.val) he
    exact Function.LeftInverse.injective s.left (I.subtype_injective he')
  exact ⟨J,ht,Projective.of_split t f.rangeRestrict hh,hj,f.rangeRestrict.comp s.r,hh⟩

end Ideal

variable {K G M ι : Type} [Field K] [Group G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι]

local notation "A" => MonoidAlgebra K G

theorem project_occurs [Fintype G] {I : Submodule A A} (d : Parts K G I ι) :
    Nonempty d.Projects ↔ HasProjective I := by
  let : FiniteDimensional K A := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  constructor
  · rintro ⟨⟨i,hi⟩⟩
    exact has_projective_of_retract (d.summandRet i) (d.indecomp i).1 hi
  · rintro ⟨J,hj,hp,h,s,hs⟩
    exact occurrence_of_retract d ⟨inclusion h,s,fun x => LinearMap.congr_fun hs x⟩ hj hp

theorem parts_one (d : Parts K G M ι) :
    Fintype.card ι = 1 ↔ Indecomposable A M := by
  have h := Family.sum_primitive d univ
  rw [d.total,card_univ] at h
  rw [← h,← primitive_one_iff]
  constructor
  · intro hp
    simpa only [map_one] using primitive_map (invariantEquiv K G M).symm hp
  · intro hp
    simpa only [map_one] using primitive_map (invariantEquiv K G M) hp

theorem project_one (d : Parts K G M ι) (hp : Projective A M) :
    Fintype.card d.Projects = 1 ↔ Indecomposable A M := by
  have h (i : ι) : Projective A (d.summand i) := by
    let s := d.summandRet i
    exact Projective.of_split s.i s.r (LinearMap.ext s.left)
  let e : d.Projects ≃ ι := ⟨Subtype.val,fun i => ⟨i,h i⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,parts_one d]

end
end CommutingLifts.LieVertices.Small
