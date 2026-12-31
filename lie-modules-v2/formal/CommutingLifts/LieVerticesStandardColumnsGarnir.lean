module

public import CommutingLifts.LieVerticesStandardColumnsEntries

/-!
# A Garnir relation in arbitrary characteristic
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

private theorem member_of_sum {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    [Fintype I] (V : Submodule K M) (f : I → M) (i : I) (h : ∑ j, f j = 0)
    (hv : ∀ j, j ≠ i → f j ∈ V) : f i ∈ V := by
  have hm : ∑ j ∈ univ.erase i, f j ∈ V :=
    V.sum_mem fun j hj => hv j (mem_erase.mp hj).1
  rw [sum_erase_eq_sub (mem_univ _), h, zero_sub] at hm
  simpa only [neg_neg] using V.neg_mem hm

namespace Tableau

variable {n : ℕ} (t : Tableau n) {P : Subgroup (Sn n)}

theorem garnirEntry_sum (h : t.Cancels P) (g : Sn n) (a : t.Tabloid) :
    ∑ q : P ⧸ t.colGroup.subgroupOf P,
      t.garnirEntry g a (Garnir.rep _ q).val = 0 := by
  exact Garnir.cancel (t.colGroup.subgroupOf P) (fun s => t.garnirEntry g a s.val)
    (fun s u hu => t.garnirEntry_right g a s.val u.val hu) (t.garnirEntry_total h g a)

variable (K : Type) [Field K]

theorem cast_garnirEntry (g s : Sn n) (a : t.Tabloid) :
    (t.garnirEntry g a s : K) =
      t.coords K (eps K s • t.orbit K (g * s)).val a := by
  have hm : (t.integralB id a (g * s) : K) = t.coords K (t.orbit K (g * s)).val a :=
    congrArg (fun M => M a (g * s)) (t.reduce_B K id)
  rw [garnirEntry, Int.cast_mul, hm, Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply]
  rfl

/-- Specialize the integral sum over coset representatives to the field. -/
theorem garnir (h : t.Cancels P) (g : Sn n) :
    ∑ q : P ⧸ t.colGroup.subgroupOf P,
      eps K (Garnir.rep _ q).val • t.orbit K (g * (Garnir.rep _ q).val) = 0 := by
  apply Subtype.ext
  apply (t.coords K).injective
  funext a
  rw [Submodule.coe_sum, map_sum, Finset.sum_apply, Submodule.coe_zero, map_zero,
    Pi.zero_apply]
  simp only [← t.cast_garnirEntry, ← Int.cast_sum, t.garnirEntry_sum h, Int.cast_zero]

/-- The identity coset contributes the original column with coefficient one. -/
theorem garnir_mem (h : t.Cancels P) (g : Sn n) (V : Submodule K (t.specht K))
    (hv : ∀ s : P, s.val ∉ t.colGroup → t.orbit K (g * s.val) ∈ V) :
    t.orbit K g ∈ V := by
  let H := t.colGroup.subgroupOf P
  let u (q : P ⧸ H) := eps K (Garnir.rep H q).val • t.orbit K (g * (Garnir.rep H q).val)
  have hu : ∑ q, u q = 0 := t.garnir K h g
  have hv' : u (Garnir.base H) ∈ V := by
    apply member_of_sum (K := K) (M := ↥(t.specht K)) V u _ hu
    exact fun q hq => V.smul_mem _ (hv _ (Garnir.rep_not_mem H hq))
  simpa only [u, Garnir.rep_base, Subgroup.coe_one, mul_one, eps_one, one_smul] using hv'

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
