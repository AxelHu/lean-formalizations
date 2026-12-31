module
public import CommutingLifts.LieVerticesTraceTest

/-!
# A projective submodule splits by extending a trace preimage before averaging
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra Submodule

variable {K G M N : Type} [Field K] [Group G] [Fintype G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K G) N] [IsScalarTower K (MonoidAlgebra K G) N]

/-- No dimension assumption on the ambient module is needed. -/
theorem projective_split (i : M →ₗ[MonoidAlgebra K G] N) (hinj : Function.Injective i)
    (hp : Module.Projective (MonoidAlgebra K G) M) :
    ∃ r : N →ₗ[MonoidAlgebra K G] M, ∀ x, r (i x) = x := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (i.restrictScalars K)
    (LinearMap.ker_eq_bot.mpr hinj)
  have h (x : M) : l (i x) = x := LinearMap.congr_fun hl x
  obtain ⟨u,hu⟩ := projective_trace hp
  refine ⟨average G (u.comp l), fun x => ?_⟩
  rw [average_apply]
  have he := LinearMap.congr_fun hu x
  rw [LinearMap.sum_apply] at he
  refine Eq.trans (sum_congr rfl fun g _ => ?_) he
  rw [conjugate_apply, ← map_smul i, LinearMap.comp_apply, h]

variable {I : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)}

/-- The retraction on the regular representation is right multiplication.
    Its value at 1 lies in the original ideal. -/
theorem proper_idempotent {x : MonoidAlgebra K G} (hx : I = span _ {x})
    (U : Submodule (MonoidAlgebra K G) I) (hne : U ≠ ⊥) (hproper : U ≠ ⊤)
    (hp : Module.Projective (MonoidAlgebra K G) U) :
    ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0 ∧ x * e ≠ x := by
  let i := I.subtype.comp U.subtype
  obtain ⟨r,hr⟩ := projective_split (K := K) (G := G) (M := U) (N := MonoidAlgebra K G) i
    (I.subtype_injective.comp U.subtype_injective) hp
  let e := i (r 1)
  have image (a : MonoidAlgebra K G) : i (r a) = a * e := by
    have he : r a = a • r 1 := (congrArg r (mul_one a).symm).trans (map_smul r a 1)
    rw [he, map_smul]
    rfl
  refine ⟨e,(r 1).val.property,?_,?_,?_⟩
  · exact (image e).symm.trans (congrArg i (hr (r 1)))
  · intro he
    apply hne
    refine (Submodule.eq_bot_iff _).mpr fun u hu => ?_
    have hu' : i (r (i ⟨u,hu⟩)) = i ⟨u,hu⟩ := congrArg i (hr _)
    rw [image, he, mul_zero] at hu'
    exact Subtype.ext hu'.symm
  · intro he
    apply hproper
    refine eq_top_iff'.mpr fun u => ?_
    have hu := hx.le u.property
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hu
    change a * x = u.val at ha
    have H : (r u.val).val = u := by
      apply Subtype.ext
      change i (r u.val) = u.val
      rw [image, ← ha, mul_assoc, he]
    exact (congrArg (fun y => y ∈ U) H).mp (r u.val).property

end Actual

end LieVertices

end
end CommutingLifts
