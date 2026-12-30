module
public import CommutingLifts.LieProportionsMatrices

/-!
# Separating columns by the relations on distinct labels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Split

open MonoidAlgebra

variable {K G M : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module (MonoidAlgebra K G) M]

/-- The target is the left regular module, so postcomposition means right multiplication. -/
theorem solve_on (u v : M →ₗ[MonoidAlgebra K G] MonoidAlgebra K G) (h : u.ker ≤ v.ker) :
    ∃ s : MonoidAlgebra K G, ∀ x, u x * s = v x := by
  let p := (u.ker.liftQ v h).comp u.quotKerEquivRange.symm.toLinearMap
  obtain ⟨q,hq⟩ := extend u.range.subtype u.range.subtype_injective p (by infer_instance)
  refine ⟨q 1, fun x => ?_⟩
  have he := hq (u.quotKerEquivRange (Submodule.Quotient.mk x))
  change q ((u.quotKerEquivRange (Submodule.Quotient.mk x)).val) =
    u.ker.liftQ v h (u.quotKerEquivRange.symm _) at he
  rw [LinearMap.quotKerEquivRange_apply_mk, LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply] at he
  change u x • q 1 = _
  rw [← map_smul, smul_eq_mul, mul_one, he]

variable {ι : Type} [Fintype ι]

/-- A relation among bracketed words kills each corresponding unbracketed word. -/
def Separates {R : Type} [Ring R] (d b : ι → R) : Prop :=
  ∀ r : ι → R, (∑ i, r i * b i) = 0 → ∀ j, r j * d j = 0

def Dual {R : Type} [Ring R] (d b s : ι → R) : Prop :=
  ∀ i j, b i * s j = if i = j then d i else 0

theorem dual_exists {d b : ι → MonoidAlgebra K G} (h : Separates d b) :
    ∃ s, Dual d b s := by
  let R := MonoidAlgebra K G
  let c (x : ι → R) (i : ι) : (ι → R) →ₗ[R] R :=
    (LinearMap.mulRight R (x i)).comp (LinearMap.proj i)
  let u := ∑ i, c b i
  have hu (r : ι → R) : u r = ∑ i, r i * b i := LinearMap.sum_apply _ (c b) r
  have sides (j : ι) : ∃ s : R, ∀ x : ι → R, u x * s = x j * d j := by
    apply solve_on u (c d j)
    intro x hx
    exact h x ((hu x).symm.trans hx) j
  choose s hs using sides
  refine ⟨s, ?_⟩
  intro i j
  have hv : u (Pi.single i 1) = b i := by
    rw [hu, sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same, one_mul]
    intro k _ hk
    rw [Pi.single_eq_of_ne hk, zero_mul]
  rw [← hv, hs, Pi.single_apply]
  split
  · subst j
    simp
  · next hne => rw [zero_mul, ite_eq_right (Ne.symm hne)]

section Construction

variable {R : Type} [Ring R] {a : R} {d b s : ι → R}

def projector (s b : ι → R) : R := ∑ i, s i * b i

omit [Fintype ι] in
theorem Dual.idem (h : Dual d b s) (hl : ∀ i, d i * b i = b i) (i : ι) :
    IsIdempotentElem (d i) := by
  have hi : b i * s i = d i := (h i i).trans (ite_eq_left rfl)
  change d i * d i = d i
  calc
    _ = d i * (b i * s i) := by rw [hi]
    _ = d i := by rw [← mul_assoc, hl, hi]

theorem Dual.fixes (h : Dual d b s) (hl : ∀ i, d i * b i = b i) (i : ι) :
    b i * projector s b = b i := by
  rw [projector, Finset.mul_sum, sum_eq_single_of_mem i (mem_univ _), ← mul_assoc,
    h i i, ite_eq_left rfl, hl]
  intro j _ hj
  rw [← mul_assoc, h i j, ite_eq_right (Ne.symm hj), zero_mul]

theorem Dual.assembled (h : Dual d b s) (hl : ∀ i, d i * b i = b i)
    (hm : ∀ i, b i ∈ principal a) :
    IsIdempotentElem (projector s b) ∧ projector s b ∈ principal a := by
  constructor
  · change (∑ i, s i * b i) * projector s b = ∑ i, s i * b i
    rw [Finset.sum_mul]
    exact sum_congr rfl (fun i _ => by rw [mul_assoc, h.fixes hl])
  · exact Submodule.sum_mem _ fun i _ => (principal a).mul_mem_left _ (hm i)

end Construction

end Split

end LieProportions

end
end CommutingLifts
