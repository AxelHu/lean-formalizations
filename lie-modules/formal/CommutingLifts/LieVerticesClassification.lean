module
public import CommutingLifts.LieVerticesCompleteFamily

/-!
# Exhaustion and comparison of the genuine projective summands of a local model
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

variable {A R M U V : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

def Retract.comp (s : Retract R M U) (t : Retract R U V) : Retract R M V :=
  ⟨s.i.comp t.i, t.r.comp s.r, fun x => by simp only [LinearMap.comp_apply, s.left, t.left]⟩

theorem Retract.inside_comp (s : Retract R M U) (t : Retract R U V) :
    Inside s.proj (s.comp t).proj := s.inside t.proj

theorem primitive_below [IsArtinian R M] {u : Module.End R M}
    (hi : IsIdempotentElem u) (hn : u ≠ 0) :
    ∃ x : Module.End R M, Primitive x ∧ Inside u x := by
  obtain ⟨ι, iι, ⟨d⟩⟩ := decompose hi
  obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero (d.total.symm ▸ hn : ∑ i, d.p i ≠ 0)
  exact ⟨d.p i, d.prim i, d.inside i⟩

theorem sum_idem [Ring A] {ι : Type} (s : Finset ι) (p : ι → A)
    (hi : ∀ i, IsIdempotentElem (p i)) (ho : ∀ i j, i ≠ j → p i * p j = 0) :
    IsIdempotentElem (∑ i ∈ s, p i) := by
  change (∑ i ∈ s, p i) * (∑ i ∈ s, p i) = _
  rw [sum_mul]
  apply sum_congr rfl
  intro i h
  rw [mul_sum, sum_eq_single_of_mem i h (fun j _ hj => ho i j hj.symm), (hi i).eq]

open MonoidAlgebra

variable {K G : Type} [Field K] [Group G] [Fintype G]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]

abbrev Parts (K G M : Type) [Field K] [Group G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    (ι : Type) [Fintype ι] := Decomposition (1 : invariantRing G (Module.End K M)) ι

omit [Fintype G] in
theorem exists_parts [FiniteDimensional K M] :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Parts K G M ι) := by
  let : IsArtinian (MonoidAlgebra K G) M := isArtinian_of_tower K (inferInstance : IsArtinian K M)
  obtain ⟨ι, iι, ⟨d⟩⟩ := decompose (show IsIdempotentElem (1 : Module.End (MonoidAlgebra K G) M)
    from one_mul _)
  exact ⟨ι, iι, ⟨by simpa only [map_one] using d.map (invariantEquiv K G M)⟩⟩

namespace Parts

variable {ι : Type} [Fintype ι] (d : Parts K G M ι)

def summand (i : ι) : Submodule (MonoidAlgebra K G) M := (asLinear (d.p i)).range

def summandRet (i : ι) : Retract (MonoidAlgebra K G) M (d.summand i) :=
  Retract.ofIdem ((d.prim i).idem.map (invariantEquiv K G M).symm)

omit [Fintype G] in
theorem indecomp (i : ι) : Indecomposable (MonoidAlgebra K G) (d.summand i) :=
  (d.summandRet i).projector_primitive.mp (d.prim i)

theorem vertex_iff [StablePowers (Module.End K M)] (P : Subgroup G) (i : ι) :
    Vertex K P (d.summand i) ↔ AtVertex P (d.p i) :=
  (d.summandRet i).vertex (d.indecomp i) P

end Parts

namespace Model

variable {P : Subgroup G} {Y : Type} [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    (c : Model K P M Y) {ι : Type} [Fintype ι] (d : Parts K G M ι)
    [StablePowers (Module.End K M)]

theorem exhaustive [Module K U] [Module (MonoidAlgebra K (Weyl P)) U]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) U]
    (s : Retract (MonoidAlgebra K (Weyl P)) Y U)
    (hp : Module.Projective (MonoidAlgebra K (Weyl P)) U)
    (hi : Indecomposable (MonoidAlgebra K (Weyl P)) U) :
    ∃ i, Vertex K P (d.summand i) ∧
      Nonempty (U ≃ₗ[MonoidAlgebra K (Weyl P)] c.label (d.summandRet i)) := by
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let z := c.realize.symm s.projector
  have hz : Primitive z := primitive_map c.realize.symm (s.projector_primitive.mpr hi)
  have hj : InNorm z := (c.trace_iff z).mpr (by
    rw [show c.realize z = _ from c.realize.apply_symm_apply _]
    exact s.projector_projective.mpr hp)
  obtain ⟨i, hv, he⟩ := every_local_class d.p d.prim d.total hz hj
  refine ⟨i, (d.vertex_iff P i).mpr hv, ?_⟩
  have ht := (d.prim i).idem.map (localize P)
  let t := Retract.ofIdem (ht.map c.onEnd)
  apply (s.projector_same t).mp
  have hs := he.map c.realize.toRingHom
  change Same (c.realize z) (c.realize (localize P (d.p i))) at hs
  rw [show c.realize z = _ from c.realize.apply_symm_apply _] at hs
  exact hs

include c in
theorem no_remainder [FiniteDimensional K Y] (S : Finset ι)
    (hoff : ∀ i ∈ S, ¬Vertex K P (d.summand i))
    {z : localRing P (Module.End K M)} (hz : IsIdempotentElem z) (hn : z ≠ 0) (hj : InNorm z)
    (ht : Inside (∑ i ∈ S, localize P (d.p i)) z) : False := by
  let : IsArtinian (MonoidAlgebra K (Weyl P)) Y :=
    isArtinian_of_tower K (inferInstance : IsArtinian K Y)
  obtain ⟨x, hx, he⟩ := primitive_below (hz.map c.onEnd)
    (mt (map_eq_zero_iff _ c.onEnd.injective).mp hn)
  let y := c.onEnd.symm x
  have hy : Inside z y := by
    have h := he.map c.onEnd.symm.toRingHom
    change Inside (c.onEnd.symm (c.onEnd z)) y at h
    rwa [c.onEnd.symm_apply_apply] at h
  have hny : InNorm y := by simpa only [hy.1] using hj.right y
  exact no_projective_remainder d.p S (fun i _ => d.prim i)
    (fun i hi => mt (d.vertex_iff P i).mpr (hoff i hi))
    (primitive_map c.onEnd.symm hx) hny (ht.restrict hy)

def remainder (S : Finset ι) := c.part (∑ i ∈ S, localize P (d.p i))

/-- The sum of the discarded images has no nonzero projective direct summand. -/
theorem projective_free [FiniteDimensional K Y] (S : Finset ι)
    (hoff : ∀ i ∈ S, ¬Vertex K P (d.summand i))
    {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K (Weyl P)) U]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) U]
    (s : Retract (MonoidAlgebra K (Weyl P)) (c.remainder d S) U)
    (hp : Module.Projective (MonoidAlgebra K (Weyl P)) U) : ¬Nontrivial U := by
  intro hn
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let u := ∑ i ∈ S, localize P (d.p i)
  have hu : IsIdempotentElem u := sum_idem _ _ (fun i => (d.prim i).idem.map (localize P))
    (localized_orthogonal d.p d.orthogonal)
  let t := Retract.ofIdem (hu.map c.onEnd)
  let z := c.realize.symm (t.comp s).projector
  have ht : Inside u z := by
    have he : Inside (c.realize u) (t.comp s).projector :=
      (t.inside_comp s).map (invariantEquiv K (Weyl P) Y).toRingHom
    have h := he.map c.realize.symm.toRingHom
    change Inside (c.realize.symm (c.realize u)) z at h
    rwa [c.realize.symm_apply_apply] at h
  refine c.no_remainder d S hoff ((t.comp s).projector_idem.map c.realize.symm) ?_ ?_ ht
  · exact mt (map_eq_zero_iff _ c.realize.symm.injective).mp ((t.comp s).projector_nonzero.mpr hn)
  · apply (c.trace_iff z).mpr
    rw [show c.realize z = _ from c.realize.apply_symm_apply _]
    exact (t.comp s).projector_projective.mpr hp

end Model

end Actual

end LieVertices

end
end CommutingLifts
