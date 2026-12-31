module
public import CommutingLifts.LieVerticesIdealNorm

/-!
# The projective trace test for arbitrary modules over a finite group algebra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra

variable {K G M N : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup N] [Module K N] [Module (MonoidAlgebra K G) N]
    [IsScalarTower K (MonoidAlgebra K G) N]

theorem from_trivial {A : Type} [Ring A] [MulSemiringAction G A]
    (a : invariantRing G A) : Traced ⊥ a ↔ ∃ u : A, ∑ g : G, g • u = a.val := by
  have hsum (v : invariantRing (⊥ : Subgroup G) A) :
      (transfer ⊥ v).val = ∑ g : G, g • v.val := by
    change ∑ g : G ⧸ (⊥ : Subgroup G), translates v g = _
    rw [← QuotientGroup.quotientBot.symm.toEquiv.sum_comp (translates v)]
    exact sum_congr rfl fun g _ => translates_mk v g
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.val, (hsum v).symm⟩
  · rintro ⟨u, h⟩
    let v : invariantRing (⊥ : Subgroup G) A := ⟨u, by
      intro g
      rw [Subgroup.smul_def, Subgroup.mem_bot.mp g.property, one_smul]⟩
    exact ⟨v, Subtype.ext ((hsum v).trans h)⟩

/-- The conjugation sum for maps with distinct source and target. -/
def average (G : Type) [Group G] [Fintype G] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Module (MonoidAlgebra K G) N]
    [IsScalarTower K (MonoidAlgebra K G) N] (u : M →ₗ[K] N) :
    M →ₗ[MonoidAlgebra K G] N := by
  let v := ∑ g : G, (act K G N g).comp (u.comp (act K G M g⁻¹))
  refine ⟨v.toAddMonoidHom, linear_of_generators v ?_⟩
  intro h x
  change (∑ g : G, (act K G N g).comp (u.comp (act K G M g⁻¹))) _ = _ • (∑ g : G,
    (act K G N g).comp (u.comp (act K G M g⁻¹))) _
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft h)]
  apply sum_congr rfl
  intro g _
  change of K G (h * g) • u (of K G (h * g)⁻¹ • of K G h • x) =
    of K G h • of K G g • u (of K G g⁻¹ • x)
  rw [← mul_smul, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
    map_mul, mul_smul]

theorem average_apply (u : M →ₗ[K] N) (x : M) :
    average G u x = ∑ g : G, of K G g • u (of K G g⁻¹ • x) :=
  LinearMap.sum_apply _ (fun g => (act K G N g).comp (u.comp (act K G M g⁻¹))) _

theorem trace_projective (u : Module.End K M) (hu : ∑ g : G, g • u = 1) :
    Module.Projective (MonoidAlgebra K G) M := by
  let p : (M →₀ MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] M :=
    Finsupp.linearCombination _ id
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (p.restrictScalars K)
    (LinearMap.range_eq_top.mpr (Finsupp.linearCombination_id_surjective _ _))
  have hsp (x : M) : p (s x) = x := LinearMap.congr_fun hs x
  refine Module.projective_def.mpr ⟨average G (s.comp u), ?_⟩
  intro x
  change p (average G (s.comp u) x) = x
  rw [average_apply, map_sum]
  simp only [map_smul, LinearMap.comp_apply, hsp]
  have h := LinearMap.congr_fun hu x
  rw [LinearMap.sum_apply] at h
  exact h

/-- Keep the coefficient of 1 in every free coordinate. -/
def cutFree (K G ι : Type) [Field K] [Group G] :
    Module.End K (ι →₀ MonoidAlgebra K G) :=
  Finsupp.mapRange.linearMap (extractor (LinearMap.id (R := MonoidAlgebra K G))
    (1 : MonoidAlgebra K G))

theorem cut_sum (ι : Type) : ∑ g : G, g • cutFree K G ι = 1 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  apply Finsupp.ext
  intro i
  rw [_root_.sum_apply]
  have hr := regular_norm (LinearMap.id (R := MonoidAlgebra K G)) (1 : MonoidAlgebra K G) (x i)
  rw [LinearMap.sum_apply, LinearMap.id_apply, smul_eq_mul, mul_one] at hr
  refine Eq.trans (sum_congr rfl fun g _ => ?_) hr
  rw [conjugate_apply, _root_.smul_apply, cutFree, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, _root_.smul_apply, conjugate_apply]

theorem trace_sandwich (i : M →ₗ[MonoidAlgebra K G] N)
    (r : N →ₗ[MonoidAlgebra K G] M) (u : Module.End K N) (hu : ∑ g : G, g • u = 1) :
    ∑ g : G, g • ((r.restrictScalars K).comp (u.comp (i.restrictScalars K))) =
      (r.comp i).restrictScalars K := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  have h := congrArg r (LinearMap.congr_fun hu (i x))
  rw [LinearMap.sum_apply, map_sum] at h
  refine Eq.trans (sum_congr rfl fun g _ => ?_) h
  simp only [conjugate_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul]

theorem projective_trace (h : Module.Projective (MonoidAlgebra K G) M) :
    ∃ u : Module.End K M, ∑ g : G, g • u = 1 := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp h
  refine ⟨_, (trace_sandwich s (Finsupp.linearCombination _ id) _ (cut_sum (K := K)
    (G := G) M)).trans ?_⟩
  exact LinearMap.ext hs

theorem higman :
    Module.Projective (MonoidAlgebra K G) M ↔
      Traced (⊥ : Subgroup G) (1 : invariantRing G (Module.End K M)) := by
  rw [from_trivial]
  exact ⟨projective_trace, fun ⟨u, hu⟩ => trace_projective u hu⟩

end Actual

end LieVertices

end
end CommutingLifts
