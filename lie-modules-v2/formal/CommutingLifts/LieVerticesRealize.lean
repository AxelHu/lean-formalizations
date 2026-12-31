module
public import CommutingLifts.LieVerticesRelative

/-!
# Reading the Brauer corner as a genuine module, with its projectivity test
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra

variable {K G M Y : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]

/-- A comparison of endomorphism algebras, with no condition on summands. -/
structure Model (K : Type) [Field K] (P : Subgroup G) (M Y : Type)
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y] where
  iso : Brauer P (Module.End K M) ≃+* Module.End K Y
  natural : ∀ (g : NormGroup P) x, iso (normalAct g x) = toWeyl P g • iso x

namespace Model

variable (c : Model K P M Y)

def realize : localRing P (Module.End K M) ≃+* invariantRing (Weyl P) (Module.End K Y) where
  toFun z := ⟨c.iso z.val, by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (c.natural g z.val).symm.trans (congrArg c.iso (z.property g))⟩
  invFun e := ⟨c.iso.symm e.val, by
    intro g
    apply c.iso.injective
    rw [c.natural, c.iso.apply_symm_apply]
    exact e.property _⟩
  left_inv z := Subtype.ext (c.iso.symm_apply_apply _)
  right_inv e := Subtype.ext (c.iso.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul c.iso _ _)
  map_add' x y := Subtype.ext (map_add c.iso _ _)

theorem image_sum [Fintype (Weyl P)] (x : Brauer P (Module.End K M)) :
    c.iso (normalSum x) = ∑ g : Weyl P, g • c.iso x := by
  unfold normalSum
  rw [map_sum]
  simp only [c.natural]
  exact (fixedEquiv P).sum_comp (fun g => g • c.iso x)

theorem trace_iff [Fintype (Weyl P)] (x : localRing P (Module.End K M)) :
    InNorm x ↔ Traced ⊥ (c.realize x) := by
  rw [from_trivial]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨c.iso d, (c.image_sum d).symm.trans (congrArg c.iso hd)⟩
  · rintro ⟨u, hu⟩
    refine ⟨c.iso.symm u, c.iso.injective ?_⟩
    rw [c.image_sum, c.iso.apply_symm_apply]
    exact hu

def onEnd : localRing P (Module.End K M) ≃+* Module.End (MonoidAlgebra K (Weyl P)) Y :=
  c.realize.trans (invariantEquiv K (Weyl P) Y).symm

/-- The actual submodule of Y cut out by a local idempotent. -/
def part (x : localRing P (Module.End K M)) : Submodule (MonoidAlgebra K (Weyl P)) Y :=
  (c.onEnd x).range

variable {x z : localRing P (Module.End K M)}

theorem projective (hx : IsIdempotentElem x) :
    Module.Projective (MonoidAlgebra K (Weyl P)) (c.part x) ↔ InNorm x := by
  let : Fintype (Weyl P) := Fintype.ofFinite _
  rw [c.trace_iff]
  exact (Retract.ofIdem (hx.map c.onEnd)).projector_projective.symm

theorem indecomposable (hx : Primitive x) :
    Indecomposable (MonoidAlgebra K (Weyl P)) (c.part x) :=
  (Retract.ofIdem (hx.idem.map c.onEnd)).primitive.mp (primitive_map c.onEnd hx)

theorem iso_iff (hx : IsIdempotentElem x) (hz : IsIdempotentElem z) :
    Nonempty (c.part x ≃ₗ[MonoidAlgebra K (Weyl P)] c.part z) ↔ Same x z := by
  refine ((Retract.ofIdem (hx.map c.onEnd)).same (Retract.ofIdem (hz.map c.onEnd))).symm.trans ?_
  refine ⟨fun h => ?_, fun h => h.map c.onEnd.toRingHom⟩
  have hu : Same (c.onEnd.symm (c.onEnd x)) (c.onEnd.symm (c.onEnd z)) :=
    h.map c.onEnd.symm.toRingHom
  rwa [c.onEnd.symm_apply_apply, c.onEnd.symm_apply_apply] at hu

variable {U V : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]

def label (s : Retract (MonoidAlgebra K G) M U) := c.part (localize P s.projector)

variable [StablePowers (Module.End K M)]

theorem label_at_vertex (s : Retract (MonoidAlgebra K G) M U)
    (hu : Indecomposable (MonoidAlgebra K G) U) (hs : Vertex K P U) :
    Indecomposable (MonoidAlgebra K (Weyl P)) (c.label s) ∧
    Module.Projective (MonoidAlgebra K (Weyl P)) (c.label s) := by
  have hv := (s.vertex hu P).mp hs
  have hl := local_primitive (s.projector_primitive.mpr hu) hv
  exact ⟨c.indecomposable hl, (c.projective hl.idem).mpr hv.in_norm⟩

theorem label_same (s : Retract (MonoidAlgebra K G) M U)
    (t : Retract (MonoidAlgebra K G) M V)
    (hu : Indecomposable (MonoidAlgebra K G) U) (hv : Indecomposable (MonoidAlgebra K G) V)
    (hs : Vertex K P U) (ht : Vertex K P V) :
    Nonempty (c.label s ≃ₗ[MonoidAlgebra K (Weyl P)] c.label t) ↔
    Nonempty (U ≃ₗ[MonoidAlgebra K G] V) := by
  have h₁ := (s.vertex hu P).mp hs
  have h₂ := (t.vertex hv P).mp ht
  exact (c.iso_iff (s.projector_idem.map (localize P)) (t.projector_idem.map (localize P))).trans
    ((local_same_iff (s.projector_primitive.mpr hu) (t.projector_primitive.mpr hv) h₁ h₂).trans
      (s.projector_same t))

end Model

end Actual

end LieVertices

end
end CommutingLifts
