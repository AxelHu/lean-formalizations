module
public import CommutingLifts.LieVerticesHeadExtension

/-!
# The multiplicity of a projective cover in an actual principal left ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual.Parts

open Module MonoidAlgebra

variable {K G D P M ι : Type} [Field K] [Group G]
    [AddCommGroup D] [Module K D] [Module (MonoidAlgebra K G) D]
    [IsScalarTower K (MonoidAlgebra K G) D]
    [AddCommGroup P] [Module (MonoidAlgebra K G) P]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype ι]

local notation "A" => MonoidAlgebra K G

variable (d : Parts K G M ι) {f : P →ₗ[MonoidAlgebra K G] D} (c : Head.Cover f)

def evaluate (f : P →ₗ[A] D) (x : M) : (d.Copies P → K) →ₗ[K] D where
  toFun b := d.assemble f b x
  map_add' b b' := by simp only [assemble,Pi.add_apply, add_smul, sum_add_distrib,
    LinearMap.add_apply]
  map_smul' a b := by
    change (∑ j : d.Copies P, (a * b j) • d.coordinate f j) x =
      a • (∑ j : d.Copies P, b j • d.coordinate f j) x
    simp only [LinearMap.sum_apply,smul_sum,LinearMap.smul_apply,mul_smul]

include c in
theorem cyclic_injective [IsSimpleModule A D] (x : M) (hx : ∀ y, ∃ a : A, a • x = y) :
    Function.Injective (d.evaluate f x) := by
  intro b b' h
  apply d.independent c
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := hx y
  rw [map_smul,map_smul]
  exact congrArg (a • ·) (show d.assemble f b x = d.assemble f b' x from h)

variable [IsSimpleModule (MonoidAlgebra K G) D] [Fintype G]
    [Module K P] [IsScalarTower K (MonoidAlgebra K G) P]

include c in
theorem cyclic_image (split : ∀ h : End A D, ∃ a : K, ∀ y, h y = a • y)
    (i : M →ₗ[A] A) (hi : Function.Injective i) (x : M) :
    (d.evaluate f x).range = (Algebra.lsmul K K D (i x)).range := by
  ext v
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨y,hy⟩ := d.extend_coordinates c i hi b
    exact ⟨y,(hy x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨b,hb⟩ := d.all_coordinates c split i y
    exact ⟨b,hb x⟩

include c in
theorem cyclic_rank (split : ∀ h : End A D, ∃ a : K, ∀ y, h y = a • y)
    (i : M →ₗ[A] A) (hi : Function.Injective i) (x : M) (hx : ∀ y, ∃ a : A, a • x = y) :
    Fintype.card (d.Copies P) = finrank K (Algebra.lsmul K K D (i x)).range := by
  rw [← d.cyclic_image c split i hi x, ← finrank_pi K]
  exact (LinearEquiv.ofInjective _ (d.cyclic_injective c x hx)).finrank_eq

include c in
/-- Lemma 7.1, for any simple module with scalar commuting algebra. -/
theorem principal_rank (split : ∀ h : End A D, ∃ a : K, ∀ y, h y = a • y) (w : A)
    (e : Parts K G (Submodule.span A {w}) ι) :
    Fintype.card (e.Copies P) = finrank K (Algebra.lsmul K K D w).range := by
  let I := Submodule.span A {w}
  let x : I := ⟨w,Submodule.mem_span_singleton_self w⟩
  apply e.cyclic_rank c split I.subtype I.subtype_injective x
  intro y
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp y.property
  exact ⟨a,Subtype.ext ha⟩

end Actual.Parts

end LieVertices

end
end CommutingLifts
