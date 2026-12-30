module
public import CommutingLifts.LieVerticesOrbitTrace

/-!
# Relative projectivity and actual vertices from a split induction counit
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra

variable {K G U M V : Type} [Field K] [Group G] [Fintype G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

/-- The usual splitting definition. In coset coordinates induction after restriction
has a copy of U at every left coset, with diagonal action and the sum as counit. -/
def Relative (K : Type) [Field K] (P : Subgroup G) (U : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U] : Prop :=
  ∃ s : U →ₗ[K] (G ⧸ P → U),
    (∀ (g : G) x q, s (of K G g • x) (g • q) = of K G g • s x q) ∧
    (∀ x, ∑ q, s x q = x)

/-- Minimality here is by inclusion, with no choice of a conjugacy representative. -/
def Vertex (K : Type) [Field K] (P : Subgroup G) (U : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U] : Prop :=
  Relative K P U ∧ ∀ Q : Subgroup G, Q < P → ¬ Relative K Q U

theorem relative_iff (P : Subgroup G) :
    Relative K P U ↔ Traced P (1 : invariantRing G (Module.End K U)) := by
  constructor
  · rintro ⟨s, he, hs⟩
    let f (q : G ⧸ P) : Module.End K U := (LinearMap.proj q).comp s
    have hf : Family G f := by
      intro g q
      apply LinearMap.ext
      intro x
      have h := he g (of K G g⁻¹ • x) q
      rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h
      exact h
    let b := ((1 : G) : G ⧸ P)
    let z : invariantRing P (Module.End K U) := ⟨f b, by
      intro p
      have h : p.val • b = b := by
        apply Eq.symm
        change ((1 : G) : G ⧸ P) = ((p.val * 1 : G) : G ⧸ P)
        apply QuotientGroup.eq.mpr
        simpa only [inv_one, mul_one, one_mul] using p.property
      rw [Subgroup.smul_def, ← hf, h]⟩
    have hc : translates z = f := by
      funext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [translates_mk, show z.val = f b from rfl, ← hf]
      exact congrArg f (congrArg (QuotientGroup.mk (s := P)) (mul_one g))
    refine ⟨z, Subtype.ext ?_⟩
    change ∑ q, translates z q = (1 : Module.End K U)
    apply LinearMap.ext
    intro x
    rw [hc, LinearMap.sum_apply]
    exact hs x
  · rintro ⟨z, hz⟩
    refine ⟨LinearMap.pi (translates z), ?_, ?_⟩
    · intro g x q
      change translates z (g • q) (of K G g • x) = of K G g • translates z q x
      rw [translates_family z, conjugate_apply, ← mul_smul, ← map_mul, inv_mul_cancel,
        map_one, one_smul]
    · intro x
      have h : ∑ q, translates z q = (1 : Module.End K U) := congrArg Subtype.val hz
      have h' := LinearMap.congr_fun h x
      rw [LinearMap.sum_apply] at h'
      exact h'

namespace Retract

variable (s : Retract (MonoidAlgebra K G) M U)

theorem relative (P : Subgroup G) : Relative K P U ↔ Traced P s.projector :=
  (relative_iff P).trans (s.projector_traced P).symm

theorem vertex [StablePowers (Module.End K M)] (h : Indecomposable (MonoidAlgebra K G) U)
    (P : Subgroup G) : Vertex K P U ↔ AtVertex P s.projector := by
  rw [(s.projector_primitive.mpr h).vertex_minimal, Vertex, s.relative]
  exact and_congr_right fun _ => forall_congr' fun Q => imp_congr_right fun _ =>
    not_congr (s.relative Q)

omit [Fintype G] [Module K U] [IsScalarTower K (MonoidAlgebra K G) U] in
theorem projector_same [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    (t : Retract (MonoidAlgebra K G) M V) :
    Same s.projector t.projector ↔ Nonempty (U ≃ₗ[MonoidAlgebra K G] V) := by
  rw [← s.same t]
  exact ⟨fun h => h.map (invariantEquiv K G M).symm.toRingHom,
    fun h => h.map (invariantEquiv K G M).toRingHom⟩

end Retract

end Actual

end LieVertices

end
end CommutingLifts
