module
public import CommutingLifts.LieVerticesIntegralBoundary

/-!
# A triangular unit minor for any flag matching over any commutative ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral

variable {D : Type} [PartialOrder D] {l m r : D}

variable (R : Type) [CommRing R]

theorem triangular {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I R)
    (w : I → ℕ) (diagonal : ∀ i, IsUnit (M i i))
    (lower : ∀ i j, M i j ≠ 0 → i = j ∨ w i < w j) :
    IsUnit M.det := by
  rw [Matrix.det_apply',sum_eq_single (1 : Equiv.Perm I)]
  · simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply]
    exact IsUnit.prod_univ_iff.mpr diagonal
  · intro σ _ h
    have missing : ∃ i, M (σ i) i = 0 := by
      by_contra! good
      have ord (i : I) := lower _ _ (good i)
      have weak (i : I) (_ : i ∈ univ) : w (σ i) ≤ w i :=
        (ord i).elim (fun e => le_of_eq (congrArg w e)) LT.lt.le
      obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! hs
        exact h (Equiv.ext hs)
      have strict := sum_lt_sum weak ⟨i,mem_univ _,(ord i).resolve_left hi⟩
      exact strict.ne (Equiv.sum_comp σ w)
    obtain ⟨i,hi⟩ := missing
    rw [prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) hi,mul_zero]
  · exact fun e => (e (mem_univ _)).elim

variable (a : Rule l r) [Fintype D]

abbrev Low (a : Rule l r) := {x : Chain l r // a.Upper x}

def minor : Matrix (Low a) (Low a) R :=
  Matrix.of fun i j => (coefficient i.val (a.mate j) : R)

theorem minor_det : IsUnit (minor R a).det := by
  apply triangular R _ (fun i => a.key i.val)
  · intro i
    obtain ⟨j,_,_,hy⟩ := a.points i
    exact (unit (x := i.val) (y := a.mate i) ⟨j,hy⟩).map (Int.castRingHom R)
  · intro i j h
    have hn : coefficient i.val (a.mate j) ≠ 0 := fun hz => h (by simp [minor,hz])
    exact (a.tri j i (nonzero hn)).imp Eq.symm id

end Flags.Integral

end LieVertices

end
end CommutingLifts
