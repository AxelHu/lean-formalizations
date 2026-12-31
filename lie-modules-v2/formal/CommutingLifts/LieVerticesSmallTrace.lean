module

public import CommutingLifts.LieVerticesSmallSubfamily
public import CommutingLifts.LieVerticesProjectIndex

/-!
# Detecting projective constituents inside a selected sum

Higman's trace criterion is used inside the invariant endomorphism
ring. A nonzero projective retract of a selected sum forces one of
the selected primitive summands to be projective.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module

section Trace

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    {P : Subgroup G} {x y : invariantRing G A}

theorem trace_smaller (ht : Traced P y) (h : Inside y x) : Traced P x := by
  simpa only [h.1] using ht.right x

theorem trace_same (ht : Traced P x) (h : Same x y) (hy : IsIdempotentElem y) :
    Traced P y := by
  obtain ⟨a,b,ha,hb⟩ := h
  have he := (ht.left b).right a
  rwa [← ha,← mul_assoc,hb,mul_assoc,hb,hy.eq] at he

theorem trace_sum {ι : Type} (S : Finset ι) (f : ι → invariantRing G A)
    (h : ∀ i ∈ S, Traced P (f i)) : Traced P (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    apply Subtype.ext
    rw [sum_empty]
    change ∑ q : G ⧸ P, rep q • (0 : A) = 0
    simp
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨a+b,?_⟩
    rw [sum_insert hi,← ha,← hb]
    apply Subtype.ext
    change ∑ q : G ⧸ P, rep q • (a.val+b.val) =
      (∑ q : G ⧸ P, rep q • a.val) + ∑ q : G ⧸ P, rep q • b.val
    simp only [smul_add,sum_add_distrib]

end Trace

variable {K G M ι : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] (d : Parts K G M ι)

local notation "A" => MonoidAlgebra K G

theorem occurrence_trace (i : ι) : Traced ⊥ (d.p i) ↔ Projective A (d.summand i) :=
  (d.summandRet i).projector_projective

theorem occurrence_of_projector [FiniteDimensional K M]
    {u : invariantRing G (End K M)} (hu : IsIdempotentElem u) (hne : u ≠ 0)
    (ht : Traced ⊥ u) {S : Finset ι} (hs : Inside (∑ i ∈ S, d.p i) u) :
    ∃ i ∈ S, Projective A (d.summand i) := by
  let : IsArtinian A M := isArtinian_of_tower K (inferInstance : IsArtinian K M)
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let E := invariantEquiv K G M
  obtain ⟨z,hz,hzu⟩ := primitive_below (hu.map E.symm) (mt (map_eq_zero_iff _ E.symm.injective).mp hne)
  have he : Inside u (E z) := by
    have h := hzu.map E.toRingHom
    change Inside (E (E.symm u)) (E z) at h
    rwa [E.apply_symm_apply] at h
  obtain ⟨i,hi,h⟩ := Family.hit d (primitive_map E hz) (hs.restrict he)
  exact ⟨i,hi,(occurrence_trace d i).mp (trace_same (trace_smaller ht he) h (d.prim i).idem)⟩

theorem occurrence_of_retract [FiniteDimensional K M]
    {U : Type} [AddCommGroup U] [Module K U] [Module A U] [IsScalarTower K A U]
    (s : Retract A M U) (hne : Nontrivial U) (hp : Projective A U) :
    Nonempty d.Projects := by
  have hi : Inside (∑ i ∈ (univ : Finset ι), d.p i) s.projector := by
    rw [d.total]
    exact ⟨one_mul _,mul_one _⟩
  obtain ⟨i,_,h⟩ := occurrence_of_projector d s.projector_idem
    (s.projector_nonzero.mpr hne) (s.projector_projective.mpr hp) hi
  exact ⟨i,h⟩

end
end CommutingLifts.LieVertices.Small
