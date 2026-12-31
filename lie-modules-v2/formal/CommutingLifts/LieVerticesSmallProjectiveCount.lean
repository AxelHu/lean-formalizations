module

public import CommutingLifts.LieVerticesSmallProjectiveSize
public import CommutingLifts.LieVerticesSmallPieces

/-!
# A count of projective occurrences from a dimension bound

Summation on the product of the selected ranges is injective.
Each primitive range has positive dimension. Projectivity forces
this dimension to be at least any p-power dividing the group order.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module

namespace Bounds

variable {K G M ι : Type} [Field K] [Group G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] (D : Parts K G M ι)

def assemble : ((i : D.Projects) → D.summand i.val) →ₗ[K] M :=
  ∑ i : D.Projects, ((D.summand i.val).subtype.restrictScalars K).comp
    (LinearMap.proj (φ := fun j : D.Projects => ↥(D.summand j.val)) i)

theorem recover (i : D.Projects) (x : (j : D.Projects) → D.summand j.val) :
    asLinear (D.p i.val) (assemble D x) = (x i).val := by
  unfold assemble
  rw [LinearMap.sum_apply,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · change asLinear (D.p i.val) (x i).val = _
    obtain ⟨y,hy⟩ := (x i).property
    rw [← hy]
    let f := (invariantEquiv K G M).symm
    exact LinearMap.congr_fun ((D.prim i.val).idem.map f).eq y
  · intro j _ hj
    change asLinear (D.p i.val) (x j).val = 0
    obtain ⟨y,hy⟩ := (x j).property
    rw [← hy]
    let f := (invariantEquiv K G M).symm
    have h : f (D.p i.val) * f (D.p j.val) = 0 := by
      rw [← map_mul,D.orthogonal _ _ (fun he => hj (Subtype.ext he.symm)),map_zero]
    exact LinearMap.congr_fun h y

theorem assemble_injective : Function.Injective (assemble D) := by
  intro x y h
  funext i
  exact Subtype.ext ((recover D i x).symm.trans
    ((congrArg (asLinear (D.p i.val)) h).trans (recover D i y)))

theorem projective_count [FiniteDimensional K M] [Fintype G] {p a : ℕ}
    [Fact p.Prime] [CharP K p] (h : p^a ∣ Nat.card G) :
    p^a * Fintype.card D.Projects ≤ finrank K M := by
  let : ∀ i : ι, Module.Finite K (D.summand i) := fun i =>
    Module.Finite.of_injective ((D.summand i).subtype.restrictScalars K)
      (D.summand i).subtype_injective
  have ht := LinearMap.finrank_le_finrank_of_injective (assemble_injective D)
  rw [Module.finrank_pi_fintype] at ht
  refine le_trans ?_ ht
  rw [mul_comm,← smul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  let : Nontrivial (D.summand i.val) := (D.indecomp i.val).1
  exact Nat.le_of_dvd Module.finrank_pos (ppower_divides (K := K) h i.property)

end Bounds

end
end CommutingLifts.LieVertices.Small
