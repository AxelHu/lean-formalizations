module
public import CommutingLifts.LieVerticesActual

/-!
# Coefficient extraction, the regular norm and a proper induced projector
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra Submodule

variable {K G M : Type} [Field K] [Group G] [AddCommGroup M] [Module K M]
  [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]

def atOne : MonoidAlgebra K G →ₗ[K] K where
  toFun r := r.coeff 1
  map_add' x y := by rw [coeff_add, add_apply]
  map_smul' r x := by rw [coeff_smul, _root_.smul_apply]; rfl

def extractor (u : M →ₗ[MonoidAlgebra K G] MonoidAlgebra K G) (e : M) : Module.End K M :=
  ((atOne.comp (u.restrictScalars K)).smulRight e)

theorem extracted (u : M →ₗ[MonoidAlgebra K G] MonoidAlgebra K G) (e : M) (g : G) (y : M) :
    (g • extractor u e) y = single g ((u y).coeff g) • e := by
  rw [conjugate_apply]
  change _ • ((u (of K G g⁻¹ • y)).coeff 1 • e) = _
  rw [map_smul, smul_eq_mul, of_apply, of_apply, coeff_single_mul_apply, one_mul, inv_inv, mul_one,
    smul_comm, ← smul_assoc, smul_single, smul_eq_mul, mul_one]

variable [Fintype G]

omit [Group G] in
theorem expand (r : MonoidAlgebra K G) : ∑ g, single g (r.coeff g) = r := by
  rw [← Finsupp.sum_fintype _ _ (fun g => single_zero g), sum_coeff_single]

theorem regular_norm (u : M →ₗ[MonoidAlgebra K G] MonoidAlgebra K G) (e : M) (y : M) :
    (∑ g : G, g • extractor u e) y = (u y) • e := by
  rw [LinearMap.sum_apply]
  simp only [extracted]
  rw [← sum_smul, expand]

variable {I : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)}

def rightOp (e : I) : Module.End (MonoidAlgebra K G) I where
  toFun x := x.val • e
  map_add' x y := add_smul x.val y.val e
  map_smul' a x := mul_smul a x.val e

theorem right_norm (e : I) :
    ∑ g : G, g • extractor I.subtype e = (rightOp e).restrictScalars K := by
  apply LinearMap.ext
  exact regular_norm I.subtype e

omit [Fintype G] in
theorem right_fixed (e : I) (g : G) :
    g • (rightOp e).restrictScalars K = (rightOp e).restrictScalars K :=
  (asInvariant K (rightOp e)).property g

omit [Fintype G] in
theorem right_proper (e : I) (hi : IsIdempotentElem e.val) (hn : e.val ≠ 0)
    {y : MonoidAlgebra K G} (hy : y ∈ I) (hp : y * e.val ≠ y) :
    let p := (rightOp e).restrictScalars K
    IsIdempotentElem p ∧ p ≠ 0 ∧ p ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val * e.val * e.val = x.val * e.val
    rw [mul_assoc, hi.eq]
  · intro h
    apply hn
    exact hi.eq.symm.trans (congrArg Subtype.val (DFunLike.congr_fun h e))
  · intro h
    exact hp (congrArg Subtype.val (DFunLike.congr_fun h (⟨y, hy⟩ : I)))

open Dynkin

/-- The induction model in the larger group algebra. -/
def induced (K : Type) [Field K] (ι : Sn 8 →* G) :
    Submodule (MonoidAlgebra K G) (MonoidAlgebra K G) :=
  span _ {mapDomainAlgHom K K ι (omegaElement K 8)}

theorem induced_projector (K : Type) [Field K] [CharP K 2]
    (ι : Sn 8 →* G) (hι : Function.Injective ι) :
    ∃ p d : Module.End K (induced K ι), (∀ g : G, g • p = p) ∧
      (∑ g : G, g • d) = p ∧ IsIdempotentElem p ∧ p ≠ 0 ∧ p ≠ 1 := by
  let f := mapDomainAlgHom K K ι
  have hf : Function.Injective f := mapDomain_injective hι
  obtain ⟨e, he, hi, hn, hp⟩ := proper_eight K
  have hfe : f e ∈ induced K ι := by
    obtain ⟨a, ha⟩ := mem_span_singleton.mp he
    change a * omegaElement K 8 = e at ha
    apply mem_span_singleton.mpr
    exact ⟨f a, (map_mul f a _).symm.trans (congrArg f ha)⟩
  let z : induced K ι := ⟨f e, hfe⟩
  refine ⟨_, _, right_fixed z, right_norm z, right_proper z (hi.map f) ?_
    (mem_span_singleton_self (f (omegaElement K 8))) ?_⟩
  · exact fun h => hn (hf (h.trans (map_zero f).symm))
  · exact fun h => hp (hf ((map_mul f _ _).trans h))

end Actual

end LieVertices

end
end CommutingLifts
