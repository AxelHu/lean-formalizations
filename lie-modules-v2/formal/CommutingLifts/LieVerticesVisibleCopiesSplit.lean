module

public import CommutingLifts.LieVerticesVisibleCopiesCoordinates
public import CommutingLifts.LieVerticesVisibleCopiesTransport

/-!
# The coordinate maps on the original normalizer summand
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Green
noncomputable section

open Actual Finset MulAction Module
open scoped Classical

variable (K : Type) [Field K] {G M S ι : Type} [Group G] (P : Subgroup G)
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    (f : invariantRing (N P) (End K M)) (hf : IsIdempotentElem f)
    (e : f.val.range ≃ₗ[K] (ι → S))
    (he : ∀ (g : P) (x y : f.val.range), y.val = MonoidAlgebra.of K G g.val • x.val →
      ∀ i, e y i = MonoidAlgebra.of K P g • e x i)

def copyRead : M →ₗ[K] (ι → S) := e.toLinearMap.comp f.val.rangeRestrict

def copyWrite : (ι → S) →ₗ[K] M := f.val.range.subtype.comp e.symm.toLinearMap

omit [Module (MonoidAlgebra K P) S] in
theorem copyWrite_read (x : M) :
    copyWrite K P f e (copyRead K P f e x) = f.val x :=
  congrArg Subtype.val (e.symm_apply_apply _)

omit [Module (MonoidAlgebra K P) S] in
include hf in
theorem copyRead_write (y : ι → S) :
    copyRead K P f e (copyWrite K P f e y) = y := by
  have h : f.val.rangeRestrict (e.symm y).val = e.symm y := by
    apply Subtype.ext
    obtain ⟨u, hu⟩ := (e.symm y).property
    change f.val (e.symm y).val = (e.symm y).val
    rw [← hu]
    exact LinearMap.congr_fun (show f.val * f.val = f.val from congrArg Subtype.val hf.eq) _
  change e (f.val.rangeRestrict (e.symm y).val) = y
  rw [h, e.apply_symm_apply]

theorem copy_act (g : P) (x : M) :
    f.val (MonoidAlgebra.of K G g.val • x) = MonoidAlgebra.of K G g.val • f.val x :=
  Restriction.commutes (down P f) g x

include he in
theorem copyRead_act (g : P) (x : M) :
    copyRead K P f e (MonoidAlgebra.of K G g.val • x) =
      MonoidAlgebra.of K P g • copyRead K P f e x := by
  funext i
  exact he g (f.val.rangeRestrict x)
    (f.val.rangeRestrict (MonoidAlgebra.of K G g.val • x)) (copy_act K P f g x) i

include hf he in
theorem copyWrite_act (g : P) (y : ι → S) :
    copyWrite K P f e (MonoidAlgebra.of K P g • y) =
      MonoidAlgebra.of K G g.val • copyWrite K P f e y := by
  have h := copyWrite_read K P f e (copyWrite K P f e y)
  rw [copyRead_write K P f hf e y] at h
  have hh := copyWrite_read K P f e (MonoidAlgebra.of K G g.val • copyWrite K P f e y)
  rw [copyRead_act K P f e he, copyRead_write K P f hf e, copy_act, ← h] at hh
  exact hh

end
end CommutingLifts.LieVertices.Green
