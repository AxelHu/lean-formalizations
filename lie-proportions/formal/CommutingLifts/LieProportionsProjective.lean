module
public import CommutingLifts.LieProportionsPlace
public import Mathlib.Algebra.Module.Projective

/-!
# Extending maps into a projective over a finite group algebra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Split

open MonoidAlgebra

variable (K G M : Type) [Field K] [Group G] [AddCommGroup M] [Module K M]
  [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]

def act : G →* Module.End K M :=
  (Algebra.lsmul K K M).toMonoidHom.comp (MonoidAlgebra.of K G)

@[simp] theorem act_apply (g : G) (x : M) :
    act K G M g x = MonoidAlgebra.of K G g • x := rfl

variable {K G M}

theorem linear_of_generators {N : Type} [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K G) N] [IsScalarTower K (MonoidAlgebra K G) N]
    (f : M →ₗ[K] N)
    (hf : ∀ (g : G) x, f (MonoidAlgebra.of K G g • x) = MonoidAlgebra.of K G g • f x)
    (r : MonoidAlgebra K G) (x : M) : f (r • x) = r • f x := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact hf g x
  | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
  | smul t a ha => rw [smul_assoc, smul_assoc, map_smul, ha]

variable {N : Type} [Fintype G] [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K G) N] [IsScalarTower K (MonoidAlgebra K G) N]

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

def atOne : MonoidAlgebra K G →ₗ[K] K where
  toFun r := r.coeff 1
  map_add' x y := by rw [coeff_add, add_apply]
  map_smul' r x := by rw [coeff_smul, _root_.smul_apply]; rfl

def cut (K G ι : Type) [Field K] [Group G] : Module.End K (ι →₀ MonoidAlgebra K G) :=
  Finsupp.mapRange.linearMap (atOne.smulRight (1 : MonoidAlgebra K G))

theorem cut_identity {ι : Type} (x : ι →₀ MonoidAlgebra K G) :
    average G (cut K G ι) x = x := by
  rw [average_apply]
  apply Finsupp.ext
  intro i
  rw [_root_.sum_apply]
  calc
    _ = ∑ g, single g ((x i).coeff g) := by
      apply sum_congr rfl
      intro g _
      rw [_root_.smul_apply, cut, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
        _root_.smul_apply]
      change of K G g * ((of K G g⁻¹ * (x i)).coeff 1 • (1 : MonoidAlgebra K G)) = _
      rw [of_apply, of_apply, coeff_single_mul_apply, inv_inv, mul_one, one_mul,
        Algebra.mul_smul_comm, mul_one, smul_single, smul_eq_mul, mul_one]
    _ = x i := by rw [← Finsupp.sum_fintype _ _ (fun g => single_zero g), sum_coeff_single]

variable {P : Type} [AddCommGroup P] [Module (MonoidAlgebra K G) P]

/-- A coefficient cut, not division by the group order. -/
theorem extend (i : M →ₗ[MonoidAlgebra K G] N) (hi : Function.Injective i)
    (u : M →ₗ[MonoidAlgebra K G] P) (hp : Module.Projective (MonoidAlgebra K G) P) :
    ∃ v : N →ₗ[MonoidAlgebra K G] P, ∀ x, v (i x) = u x := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp hp
  obtain ⟨t, ht⟩ := LinearMap.exists_leftInverse_of_injective (i.restrictScalars K)
    (LinearMap.ker_eq_bot.mpr hi)
  have hti (x : M) : t (i x) = x := LinearMap.congr_fun ht x
  let a := (cut K G P).comp (((s.comp u).restrictScalars K).comp t)
  refine ⟨(Finsupp.linearCombination _ id).comp (average G a), fun x => ?_⟩
  suffices he : average G a (i x) = s (u x) by
    rw [LinearMap.comp_apply, he]
    exact hs (u x)
  rw [← cut_identity (s (u x)), average_apply, average_apply]
  apply sum_congr rfl
  intro g _
  rw [← map_smul i]
  simp only [a, LinearMap.comp_apply, LinearMap.restrictScalars_apply, hti]
  rw [map_smul, map_smul]

theorem retract (i : M →ₗ[MonoidAlgebra K G] N) (hi : Function.Injective i)
    (hp : Module.Projective (MonoidAlgebra K G) M) :
    ∃ v : N →ₗ[MonoidAlgebra K G] M, ∀ x, v (i x) = x :=
  extend i hi (LinearMap.id (R := MonoidAlgebra K G)) hp

section Ideals

variable {R : Type} [Ring R]

theorem mem_principal {x e : R} (he : IsIdempotentElem e) :
    x ∈ Submodule.span R {e} ↔ x*e = x := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    change a*e*e = a*e
    rw [mul_assoc, he.eq]
  · intro hx
    exact ⟨x, hx⟩

theorem principal_projective {e : R} (he : IsIdempotentElem e) :
    Module.Projective R (Submodule.span R {e}) := by
  let I := Submodule.span R {e}
  let r := (LinearMap.mulRight R e).codRestrict I (fun x => Submodule.mem_span_singleton.mpr ⟨x, rfl⟩)
  apply Module.Projective.of_split I.subtype r
  exact LinearMap.ext fun x => Subtype.ext ((mem_principal he).mp x.property)

end Ideals

theorem projective_ideal (I : Ideal (MonoidAlgebra K G))
    (hI : Module.Projective (MonoidAlgebra K G) I) :
    ∃ e : MonoidAlgebra K G, IsIdempotentElem e ∧ I = Submodule.span (MonoidAlgebra K G) {e} := by
  obtain ⟨r, hr⟩ := retract I.subtype I.subtype_injective hI
  let e := (r 1).val
  have he (x : MonoidAlgebra K G) (hx : x ∈ I) : x * e = x := by
    change (x • r 1).val = x
    rw [← map_smul, smul_eq_mul, mul_one]
    exact congrArg Subtype.val (hr ⟨x, hx⟩)
  refine ⟨e, he e (r 1).property, le_antisymm ?_ ?_⟩
  · exact fun x hx => Submodule.mem_span_singleton.mpr ⟨x, he x hx⟩
  · exact (Ideal.span_singleton_le_iff_mem I).mpr (r 1).property

end Split

end LieProportions

end
end CommutingLifts
