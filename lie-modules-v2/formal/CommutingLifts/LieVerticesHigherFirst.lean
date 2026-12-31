module

public import CommutingLifts.LieVerticesHigherShortExact

/-!
# The cokernel of the map on invariants in degree one
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {K : Type} [AddCommGroup K] [Module R K]

namespace AcyclicSequence

variable {C : Model R G} {κ : Rep R G K} {σ : Rep R G M} {ρ : Rep R G A}
    (q : AcyclicSequence C κ σ ρ)

/-- At degree one one must divide by the image on invariants.
This term is retained even for nonsplit sequences. -/
def firstIso : C.H κ 1 ≃ₗ[R] q.first.H := by
  let a := q.arrow 0
  let j := (0 : A →ₗ[R] (C.idx 2 → M)).prod (diag R (C.idx 1))
  refine (q.fibreIso 0).trans (q.first.byMap a.fibre j ?_ ?_ ?_).symm
  · intro x hx
    have hx' := (C.start ρ (diag R (C.idx 1) x)).mpr ((test_zero _ _).mp hx)
    exact (a.fibre_cycles 0 _).mpr ⟨map_zero _, (map_zero _).trans hx'.symm⟩
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,he⟩ := (a.fibre_cycles x y).mp hxy
    obtain ⟨t,rfl⟩ := q.acyclic 0 x hx
    let w := y - a.l t
    have hw : C.d ρ 1 w = 0 := by
      change (C.window ρ 0).d (y - a.l t) = 0
      rw [map_sub,sub_eq_zero]
      exact he.symm.trans (a.comm t)
    refine ⟨w C.pt,(t,0),(test_zero _ _).mpr ((C.start _ w).mp hw),?_⟩
    refine Prod.ext (zero_add _) ?_
    let z : (C.window ρ 0).mid.carrier := (j (w C.pt)).2
    change z + (a.l t - (C.window ρ 0).u 0) = y
    rw [show z = w from C.base_const w,map_zero,sub_zero]
    exact sub_add_cancel _ _
  intro x _
  constructor
  · rintro ⟨⟨t,z⟩,he⟩
    have ht : C.d σ 1 t = 0 := congrArg Prod.fst he
    have hx : post q.f t - C.d ρ 0 z = diag R (C.idx 1) x := congrArg Prod.snd he
    rw [C.vacuous z,map_zero,sub_zero] at hx
    exact ⟨⟨t C.pt,(fixed_mem _ _).mpr ((C.start _ _).mp ht)⟩,congrFun hx C.pt⟩
  rintro ⟨v,rfl⟩
  refine ⟨(diag R (C.idx 1) v.val,0),Prod.ext ?_ ?_⟩
  · exact (C.start σ _).mpr ((fixed_mem _ _).mp v.property)
  change post q.f (diag R (C.idx 1) v.val) - C.d ρ 0 0 = _
  rw [map_zero,sub_zero]
  rfl

end AcyclicSequence

end
end CommutingLifts.LieVertices.Higher
