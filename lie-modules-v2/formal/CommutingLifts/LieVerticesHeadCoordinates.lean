module
public import CommutingLifts.LieVerticesSimpleHead
public import CommutingLifts.LieVerticesProjectiveEmbed

/-!
# Independent head coordinates on a primitive decomposition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open Module

variable {K G D P M ι : Type} [Field K] [Group G]
    [AddCommGroup D] [Module K D] [Module (MonoidAlgebra K G) D]
    [IsScalarTower K (MonoidAlgebra K G) D]
    [AddCommGroup P] [Module K P] [Module (MonoidAlgebra K G) P]
    [IsScalarTower K (MonoidAlgebra K G) P]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype ι]

local notation "A" => MonoidAlgebra K G

/-- Extension along any injection into any ambient module. -/
theorem projective_extend [Fintype G] {N : Type} [AddCommGroup N] [Module K N] [Module A N]
    [IsScalarTower K A N] (i : M →ₗ[A] N) (hi : Function.Injective i)
    (hp : Projective A P) (f : M →ₗ[A] P) :
    ∃ r : N →ₗ[A] P, ∀ x, r (i x) = f x := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (i.restrictScalars K)
    (LinearMap.ker_eq_bot.mpr hi)
  have h (x : M) : l (i x) = x := LinearMap.congr_fun hl x
  obtain ⟨u,hu⟩ := projective_trace hp
  refine ⟨average G (u.comp ((f.restrictScalars K).comp l)), fun x => ?_⟩
  rw [average_apply]
  have he := LinearMap.congr_fun hu (f x)
  rw [LinearMap.sum_apply] at he
  refine Eq.trans (sum_congr rfl fun g _ => ?_) he
  rw [conjugate_apply, ← map_smul i, LinearMap.comp_apply, LinearMap.comp_apply, h,
    LinearMap.restrictScalars_apply, map_smul f]

namespace Parts

variable (d : Parts K G M ι)

theorem cross {i j : ι} (h : i ≠ j) (x : d.summand j) :
    (d.summandRet i).r ((d.summandRet j).i x) = 0 := by
  apply Subtype.ext
  have ht : asLinear (d.p i) * asLinear (d.p j) = 0 := by
    change (invariantEquiv K G M).symm (d.p i) * (invariantEquiv K G M).symm (d.p j) = 0
    rw [← map_mul,d.orthogonal i j h,map_zero]
  obtain ⟨x,y,rfl⟩ := x
  exact LinearMap.congr_fun ht y

theorem ext_by_parts {U : Type} [AddCommGroup U] [Module A U]
    (f g : M →ₗ[A] U)
    (he : ∀ i x, f ((d.summandRet i).i x) = g ((d.summandRet i).i x)) : f = g := by
  have ht : ∑ i, asLinear (d.p i) = (1 : End A M) := by
    change ∑ i, (invariantEquiv K G M).symm (d.p i) = (1 : End A M)
    rw [← map_sum,d.total,map_one]
  apply LinearMap.ext
  intro x
  have hx : ∑ i, asLinear (d.p i) x = x := by rw [← LinearMap.sum_apply,ht]; rfl
  rw [← hx,map_sum,map_sum]
  exact sum_congr rfl fun i _ => he i ((d.summandRet i).r x)

abbrev Copies (P : Type) [AddCommGroup P] [Module A P] :=
  {i : ι // Nonempty (d.summand i ≃ₗ[A] P)}

def copyIso (j : d.Copies P) : d.summand j.val ≃ₗ[A] P := Classical.choice j.property

def coordinate (f : P →ₗ[A] D) (j : d.Copies P) : M →ₗ[A] D :=
  f.comp ((d.copyIso j).toLinearMap.comp (d.summandRet j.val).r)

def assemble (f : P →ₗ[A] D) (b : d.Copies P → K) : M →ₗ[A] D :=
  ∑ j : d.Copies P, b j • d.coordinate f j

omit [Module K P] [IsScalarTower K A P] in
theorem own (f : P →ₗ[A] D) (b : d.Copies P → K) (j : d.Copies P) (x : d.summand j.val) :
    d.assemble f b ((d.summandRet j.val).i x) = b j • f (d.copyIso j x) := by
  rw [assemble,LinearMap.sum_apply,sum_eq_single_of_mem j (mem_univ j)]
  · change b j • f (d.copyIso j ((d.summandRet j.val).r ((d.summandRet j.val).i x))) = _
    rw [Retract.left]
  intro k _ hk
  change b k • f (d.copyIso k ((d.summandRet k.val).r ((d.summandRet j.val).i x))) = _
  rw [d.cross (fun e => hk (Subtype.ext e)),map_zero,map_zero,smul_zero]

omit [Module K P] [IsScalarTower K A P] in
theorem other (f : P →ₗ[A] D) (b : d.Copies P → K) {i : ι} (h : ¬Nonempty (d.summand i ≃ₗ[A] P))
    (x : d.summand i) : d.assemble f b ((d.summandRet i).i x) = 0 := by
  rw [assemble,LinearMap.sum_apply]
  apply sum_eq_zero
  intro j _
  have hj : j.val ≠ i := fun e => h (e ▸ j.property)
  change b j • f (d.copyIso j ((d.summandRet j.val).r ((d.summandRet i).i x))) = _
  rw [d.cross hj,map_zero,map_zero,smul_zero]

end Parts

end Actual

end LieVertices

end
end CommutingLifts
