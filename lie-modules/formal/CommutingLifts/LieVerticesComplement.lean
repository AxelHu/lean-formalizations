module
public import CommutingLifts.LieVerticesRetracts
public import CommutingLifts.LieVerticesSixteen

/-!
# Every complement of a projective in the sixteen-letter Lie ideal splits
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra Dynkin

variable {K G M U : Type} [Field K] [Group G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

def corner (i : M →ₗ[MonoidAlgebra K G] U) (r : U →ₗ[MonoidAlgebra K G] M) :
    Module.End K M →ₗ[K] Module.End K U where
  toFun a := (i.restrictScalars K).comp (a.comp (r.restrictScalars K))
  map_add' a b := by ext x; exact map_add i _ _
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    exact map_smul (i.restrictScalars K) c (a (r x))

theorem corner_equivariant (i : M →ₗ[MonoidAlgebra K G] U) (r : U →ₗ[MonoidAlgebra K G] M)
    (a : Module.End K M) (g : G) : corner i r (g • a) = g • corner i r a := by
  apply LinearMap.ext
  intro x
  change i ((g • a) (r x)) = _
  rw [conjugate_apply, conjugate_apply, map_smul]
  change _ = _ • i (a (r _))
  rw [map_smul r]

theorem corner_transfer [Fintype G] {P : Subgroup G} {a : invariantRing G (Module.End K M)}
    {b : invariantRing G (Module.End K U)} (i : M →ₗ[MonoidAlgebra K G] U)
    (r : U →ₗ[MonoidAlgebra K G] M) (h : corner i r a.val = b.val) (ha : Traced P a) :
    Traced P b := by
  obtain ⟨x, rfl⟩ := ha
  let y : invariantRing P (Module.End K U) := ⟨corner i r x.val, by
    intro g
    rw [Subgroup.smul_def, ← corner_equivariant, show g.val • x.val = x.val from x.property g]⟩
  refine ⟨y, Subtype.ext (Eq.trans ?_ h)⟩
  change ∑ q : G ⧸ P, rep q • corner i r x.val = corner i r (∑ q : G ⧸ P, rep q • x.val)
  rw [map_sum]
  exact sum_congr rfl fun q _ => (corner_equivariant i r _ _).symm

namespace Retract

variable (s : Retract (MonoidAlgebra K G) M U)

def projector : invariantRing G (Module.End K M) :=
  invariantEquiv K G M s.proj

omit [Module K U] [IsScalarTower K (MonoidAlgebra K G) U] in
theorem projector_idem : IsIdempotentElem s.projector := s.idem.map (invariantEquiv K G M)

omit [Module K U] [IsScalarTower K (MonoidAlgebra K G) U] in
theorem projector_nonzero : s.projector ≠ 0 ↔ Nontrivial U := by
  unfold projector
  rw [Ne, map_eq_zero_iff _ (invariantEquiv K G M).injective]
  exact s.ne_zero

omit [Module K U] [IsScalarTower K (MonoidAlgebra K G) U] in
theorem projector_primitive : Primitive s.projector ↔ Indecomposable (MonoidAlgebra K G) U := by
  rw [← s.primitive]
  exact ⟨primitive_map (invariantEquiv K G M).symm, primitive_map (invariantEquiv K G M)⟩

theorem projector_traced [Fintype G] (P : Subgroup G) :
    Traced P s.projector ↔ Traced P (1 : invariantRing G (Module.End K U)) := by
  constructor
  · apply corner_transfer s.r s.i
    apply LinearMap.ext
    intro u
    change s.r (s.i (s.r (s.i u))) = u
    rw [s.left, s.left]
  · exact corner_transfer s.i s.r rfl

theorem projector_projective [Fintype G] :
    Traced ⊥ s.projector ↔ Module.Projective (MonoidAlgebra K G) U :=
  (s.projector_traced ⊥).trans higman.symm

end Retract

/-- No maximality or minimality hypothesis on the removed projective. -/
theorem sixteen_complement (K : Type) [Field K] [CharP K 2] (c : FlagComparison K)
    {U V : Submodule (GroupRing K 16) (lie K 16)}
    (h : IsCompl U V) (hp : Module.Projective (GroupRing K 16) V) :
    Decomposable (GroupRing K 16) U := by
  let u := Retract.ofCompl h
  let v := Retract.ofCompl h.symm
  have he : u.projector + v.projector = 1 := by
    change invariantEquiv K (Sn 16) (lie K 16) u.proj + invariantEquiv K (Sn 16) (lie K 16) v.proj = 1
    rw [← map_add, show u.proj + v.proj = 1 from Submodule.projection_add_projection_eq_id h, map_one]
  obtain ⟨hne, hn⟩ := sixteen K c he (v.projector_projective.mpr hp)
  exact by_contra fun hc => hn (u.projector_primitive.mpr ⟨u.projector_nonzero.mp hne, hc⟩)

end Actual

end LieVertices

end
end CommutingLifts
