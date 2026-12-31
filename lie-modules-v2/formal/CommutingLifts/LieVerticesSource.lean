module
public import CommutingLifts.LieVerticesInduction

/-!
# Sources as summands of restriction and induction, and the full-vertex comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra

variable {K G U M Z Y V : Type} [Field K] [Group G] {P : Subgroup G}
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K P) M] [IsScalarTower K (MonoidAlgebra K P) M]

/-- M is a realization of restriction of U. -/
structure Restriction (K : Type) [Field K] (P : Subgroup G) (U M : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K P) M] where
  iso : M ≃ₗ[K] U
  equivariant : ∀ (p : P) x, iso (of K P p • x) = of K G p.val • iso x

namespace Restriction

variable (c : Restriction K P U M)

omit [IsScalarTower K (MonoidAlgebra K G) U] [IsScalarTower K (MonoidAlgebra K P) M] in
theorem back (p : P) (u : U) :
    c.iso.symm (of K G p.val • u) = of K P p • c.iso.symm u := by
  apply c.iso.injective
  rw [c.equivariant, c.iso.apply_symm_apply, c.iso.apply_symm_apply]

theorem end_action (p : P) (f : Module.End K M) :
    c.iso.conjRingEquiv (p • f) = p.val • c.iso.conjRingEquiv f := by
  apply LinearMap.ext
  intro u
  change c.iso ((p • f) (c.iso.symm u)) = _
  rw [conjugate_apply, c.equivariant, conjugate_apply]
  change _ = _ • c.iso (f (c.iso.symm _))
  rw [← Subgroup.coe_inv, c.back]

theorem commutes (u : invariantRing P (Module.End K U)) (p : P) (x : U) :
    u.val (of K G p.val • x) = of K G p.val • u.val x := by
  have he : p.val • u.val = u.val := u.property p
  have hh := LinearMap.congr_fun he (of K G p.val • x)
  rw [conjugate_apply, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hh
  exact hh.symm

variable [Fintype G] [Fintype P]

omit [Fintype P] in
theorem induces {W : Type} [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K P) W]
    [IsScalarTower K (MonoidAlgebra K P) W] (s : Retract (MonoidAlgebra K P) M W)
    (u : invariantRing P (Module.End K U))
    (h : transfer P (u * sendInvariant c.iso.conjRingEquiv c.end_action s.projector) = 1) :
    InInduction K P U W := by
  let a := u.val.comp (c.iso.toLinearMap.comp (s.i.restrictScalars K))
  let b := (s.r.restrictScalars K).comp c.iso.symm.toLinearMap
  apply coind_split a b
  · intro p w
    change u.val (c.iso (s.i (of K P p • w))) = _
    rw [map_smul, c.equivariant, commutes]
    rfl
  · intro p x
    change s.r (c.iso.symm (of K G p.val • x)) = _
    rw [c.back, map_smul]
    rfl
  · exact congrArg Subtype.val h

/-- Choose one actual summand of restriction, and prove both the vertex
condition and a split embedding of U in its induction to G. -/
theorem source [FiniteDimensional K U] [FiniteDimensional K M]
    (hu : Indecomposable (MonoidAlgebra K G) U) (hv : Vertex K P U)
    (c : Restriction K P U M) :
    ∃ W : Submodule (MonoidAlgebra K P) M, Nonempty (Retract (MonoidAlgebra K P) M W) ∧
      Indecomposable (MonoidAlgebra K P) W ∧ Vertex K (⊤ : Subgroup P) W ∧
      InInduction K P U W := by
  let : StablePowers (Module.End K U) := StablePowers.finite_dimension K _
  let : StablePowers (Module.End K M) := StablePowers.finite_dimension K _
  let r : Retract (MonoidAlgebra K G) U U := ⟨LinearMap.id, LinearMap.id, fun _ => rfl⟩
  have hi : Primitive (1 : invariantRing G (Module.End K U)) := r.projector_primitive.mpr hu
  have ht : AtVertex P (1 : invariantRing G (Module.End K U)) := (r.vertex hu P).mp hv
  obtain ⟨ι, iι, ⟨d⟩⟩ := exists_parts (K := K) (G := P) (M := M)
  obtain ⟨j, hj, a, ha⟩ := select_source c.iso.conjRingEquiv c.end_action hi ht d
  exact ⟨d.summand j, ⟨d.summandRet j⟩, d.indecomp j, (d.vertex_iff ⊤ j).mpr hj,
    c.induces (d.summandRet j) a ha⟩

end Restriction

variable [Fintype G] [AddCommGroup Z] [Module K Z]
    [Module (MonoidAlgebra K G) Z] [IsScalarTower K (MonoidAlgebra K G) Z]
    [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]

theorem common_cap [FiniteDimensional K Z]
    (θ : Brauer (⊤ : Subgroup G) (Module.End K Z) ≃+* Module.End K Y)
    (s : Retract (MonoidAlgebra K G) Z U) (t : Retract (MonoidAlgebra K G) Z V)
    (hu : Indecomposable (MonoidAlgebra K G) U) (hv : Indecomposable (MonoidAlgebra K G) V)
    (hs : Vertex K (⊤ : Subgroup G) U) (ht : Vertex K (⊤ : Subgroup G) V) :
    Nonempty (U ≃ₗ[MonoidAlgebra K G] V) := by
  let : StablePowers (Module.End K Z) := StablePowers.finite_dimension K _
  apply (s.projector_same t).mp
  exact same_at_top θ (s.projector_primitive.mpr hu) (t.projector_primitive.mpr hv)
    ((s.vertex hu ⊤).mp hs) ((t.vertex hv ⊤).mp ht)

theorem count_caps [FiniteDimensional K Z]
    (θ : Brauer (⊤ : Subgroup G) (Module.End K Z) ≃+* Module.End K Y)
    {ι : Type} [Fintype ι] (d : Parts K G Z ι) :
    Module.finrank K Y = Fintype.card {i // Vertex K (⊤ : Subgroup G) (d.summand i)} := by
  let : StablePowers (Module.End K Z) := StablePowers.finite_dimension K _
  rw [count_at_top θ d]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => (d.vertex_iff ⊤ i).symm))

/-- For the mixed comparison it suffices that the ambient module Z contains
both restriction and the proposed cap. The actual source is located inside M. -/
theorem mixed_source [Fintype P] [FiniteDimensional K U] [FiniteDimensional K M]
    {Z S : Type} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    [Module (MonoidAlgebra K P) Z] [IsScalarTower K (MonoidAlgebra K P) Z]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]
    (θ : Brauer (⊤ : Subgroup P) (Module.End K Z) ≃+* Module.End K Y)
    (c : Restriction K P U M) (a : Retract (MonoidAlgebra K P) Z M)
    (b : Retract (MonoidAlgebra K P) Z S)
    (hu : Indecomposable (MonoidAlgebra K G) U) (hv : Vertex K P U)
    (hs : Indecomposable (MonoidAlgebra K P) S) (ht : Vertex K (⊤ : Subgroup P) S) :
    ∃ W : Submodule (MonoidAlgebra K P) M, Nonempty (Retract (MonoidAlgebra K P) M W) ∧
      Nonempty (W ≃ₗ[MonoidAlgebra K P] S) ∧ InInduction K P U W := by
  obtain ⟨W, ⟨t⟩, hw, he, hi⟩ := c.source hu hv
  exact ⟨W, ⟨t⟩, common_cap θ (a.comp t) b hw hs he ht, hi⟩

end Actual

end LieVertices

end
end CommutingLifts
