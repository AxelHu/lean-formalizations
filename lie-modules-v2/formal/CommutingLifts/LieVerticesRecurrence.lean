module
public import CommutingLifts.LieVerticesRows

/-!
# The degreewise integral recurrence from a sum of cyclic rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cohomology

variable {R : Type} [CommRing R] {I J : Type}

def tail (Q : J → Adjacent R) (p : R) :=
  Window.family fun j => ((Q j).scalar p).fibre

def tailIso (Q : J → Adjacent R) (p : R)
    (hn : ∀ j, IsSMulRegular (Q j).N p)
    (hp : ∀ j, IsSMulRegular (Q j).P p) :
    (tail Q p).H ≃ₗ[R] (∀ j, ((Q j).modWindow p).H) :=
  (Window.familyIso _).trans (LinearEquiv.piCongrRight fun j =>
    (Q j).pairIso p (hn j) (hp j))

/-- Cochain-level interface for one step in the positive-degree
calculation. D is the input in degree i. The two windows of Q j are
centred 2j degrees earlier. The set I indexes all complements but one.
The original map f has the cochain lifts from a short exact sequence.
The comparison e supplies the Shapiro quasi-isomorphism in adjacent
degrees. Its composite with f must be the scalar times summation in
row zero, literally as maps of cochains.

The isomorphism is of modules, including extensions between the two rows. -/
def recurrence (I : Type) [Fintype I] (D : Adjacent R) (Q : J → Adjacent R) (p : R)
    (dn : IsSMulRegular D.N p) (dp : IsSMulRegular D.P p)
    (qn : ∀ j, IsSMulRegular (Q j).N p)
    (qp : ∀ j, IsSMulRegular (Q j).P p)
    {A : Window R} (f : Arrow A (D.low.prod (tail Q p)))
    (onto : Function.Surjective f.l)
    (lift : ∀ t, ∃ a, A.u a = 0 ∧ f.l a = (D.low.prod (tail Q p)).u t)
    (e : Replacement (Arrow.copies I D.high) A)
    (prev : f.Earlier e) (comm : f.pull e = (D.scalar p).row I (tail Q p)) :
    f.kernel.H ≃ₗ[R]
      (D.modWindow p).H × ((I → D.high.H) × (∀ j, ((Q j).modWindow p).H)) := by
  let z : f.kernel.H ≃ₗ[R] (f.pull e).fibre.H :=
    (f.kernelIso onto lift).trans (f.replace e prev).symm
  rw [comm] at z
  exact z.trans (((D.scalar p).rowIso I (tail Q p)).trans
    (LinearEquiv.prodCongr (D.pairIso p dn dp)
      (LinearEquiv.prodCongr (LinearEquiv.refl R _) (tailIso Q p qn qp))))

theorem killed_mod (D : Adjacent R) (p : R) (x : (D.modWindow p).H) : p • x = 0 := by
  obtain ⟨v,rfl⟩ := Window.rep _ x
  rw [← map_smul, Window.exact_iff]
  refine ⟨0, ?_⟩
  rw [map_zero]
  change 0 = p • (v.val : Adjacent.red p D.M)
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective (Adjacent.multiples p D.M) v.val
  have he : (Adjacent.multiples p D.M).mkQ y = v.val := hy
  rw [← he]
  exact ((map_smul (Adjacent.multiples p D.M).mkQ p y).symm.trans
    ((Adjacent.red_zero p D.M _).mpr ⟨y,rfl⟩)).symm

/-- In positive degrees an annihilator for the previous step remains
an annihilator at this step. -/
theorem killed {X : Type} [AddCommGroup X] [Module R X]
    (D : Adjacent R) (Q : J → Adjacent R) (p : R)
    (e : X ≃ₗ[R] (D.modWindow p).H × ((I → D.high.H) ×
      (∀ j, ((Q j).modWindow p).H))) (ih : ∀ x : D.high.H, p • x = 0)
    (x : X) : p • x = 0 := by
  apply e.injective
  rw [map_smul, map_zero]
  apply Prod.ext
  · exact killed_mod D p _
  · exact Prod.ext (funext fun i => ih ((e x).2.1 i))
      (funext fun j => killed_mod (Q j) p ((e x).2.2 j))

end Cohomology

end LieVertices

end
end CommutingLifts
