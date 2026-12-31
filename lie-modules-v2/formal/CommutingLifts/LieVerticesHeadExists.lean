module
public import CommutingLifts.LieVerticesHeadRank

/-!
# A cover for every simple module from any primitive decomposition of the regular module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open Module MonoidAlgebra

variable {K G D P M ι : Type} [Field K] [Group G]
    [AddCommGroup D] [Module K D] [Module (MonoidAlgebra K G) D]
    [IsScalarTower K (MonoidAlgebra K G) D] [IsSimpleModule (MonoidAlgebra K G) D]
    [AddCommGroup P] [Module K P] [Module (MonoidAlgebra K G) P]
    [IsScalarTower K (MonoidAlgebra K G) P] [Fintype ι]

local notation "A" => MonoidAlgebra K G

theorem group_stable [FiniteDimensional K P] : StablePowers (End A P) := by
  let : StablePowers (End K P) := StablePowers.finite_dimension K _
  exact StablePowers.quotient (invariantEquiv K G P).symm.toRingHom
    (invariantEquiv K G P).symm.surjective

theorem Parts.find_cover (D : Type) [AddCommGroup D] [Module A D] [IsSimpleModule A D]
    (d : Parts K G A ι) [Fintype G] :
    ∃ j, ∃ f : d.summand j →ₗ[A] D, Head.Cover f := by
  obtain ⟨a,ha⟩ := @exists_ne D (IsSimpleModule.nontrivial A D) 0
  let g := LinearMap.toSpanSingleton A D a
  have hn : ∃ j, g.comp (d.summandRet j).i ≠ 0 := by
    by_contra! h
    have he : g = 0 := d.ext_by_parts _ _ fun i x => LinearMap.congr_fun (h i) x
    exact ha ((one_smul A a).symm.trans (LinearMap.congr_fun he 1))
  obtain ⟨j,hj⟩ := hn
  let s := d.summandRet j
  let : FiniteDimensional K A := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  let : FiniteDimensional K (d.summand j) :=
    Module.Finite.of_injective (s.i.restrictScalars K) (Function.LeftInverse.injective s.left)
  let : StablePowers (End A (d.summand j)) := group_stable (K := K)
  exact ⟨j,_,Head.of_projective (d.indecomp j)
    (Projective.of_split s.i s.r (LinearMap.ext s.left)) hj⟩

theorem exists_cover (K G D : Type) [Field K] [Group G] [Fintype G]
    [AddCommGroup D] [Module (MonoidAlgebra K G) D] [IsSimpleModule (MonoidAlgebra K G) D] :
    ∃ P : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G),
      Indecomposable (MonoidAlgebra K G) P ∧
        ∃ f : P →ₗ[MonoidAlgebra K G] D, Head.Cover f := by
  let : FiniteDimensional K (MonoidAlgebra K G) := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  obtain ⟨ι,fi,⟨d⟩⟩ := exists_parts (K := K) (G := G) (M := MonoidAlgebra K G)
  obtain ⟨j,h⟩ := d.find_cover D
  exact ⟨_,d.indecomp j,h⟩

/-- The local Dynkin multiplicity, for each split simple label and every
    complete primitive decomposition of the original Lie ideal. -/
theorem lie_multiplicity {n : ℕ} {S T : Type} [AddCommGroup S] [Module K S]
    [Module (Dynkin.GroupRing K n) S] [IsScalarTower K (Dynkin.GroupRing K n) S]
    [IsSimpleModule (Dynkin.GroupRing K n) S] [AddCommGroup T] [Module K T]
    [Module (Dynkin.GroupRing K n) T] [IsScalarTower K (Dynkin.GroupRing K n) T]
    {f : T →ₗ[Dynkin.GroupRing K n] S} (c : Head.Cover f)
    (split : ∀ h : End (Dynkin.GroupRing K n) S, ∃ a : K, ∀ y, h y = a • y)
    (d : Parts K (Dynkin.Sn n) (Dynkin.lie K n) ι) :
    Fintype.card (d.Copies T) =
      finrank K (Algebra.lsmul K K S (Dynkin.omegaElement K n)).range :=
  Parts.principal_rank c split _ d

end Actual

end LieVertices

end
end CommutingLifts
