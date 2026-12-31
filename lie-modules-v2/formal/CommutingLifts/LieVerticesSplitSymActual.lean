module

public import CommutingLifts.LieVerticesSplitSymExtension
public import CommutingLifts.LieVerticesCatalogue

/-!
# Scalar commutants and the two Dynkin rank formulae
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SplitSym
noncomputable section

open Module Finset Actual Dynkin
open Flags.Partition
open _root_.CommutingLifts.LieVertices.Small
open scoped Classical

/-- Over every field of positive characteristic, the simple modules of
the symmetric group are split. This includes the empty letter set. -/
theorem simple_split (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ)
    (D : Type) [AddCommGroup D] [Module K D] [Module (GroupRing K n) D]
    [IsScalarTower K (GroupRing K n) D] [IsSimpleModule (GroupRing K n) D]
    (h : End (GroupRing K n) D) : ∃ a : K, ∀ y, h y = a • y :=
  scalar_end (I := Letter n) (K := K) p h

variable {K ι : Type} [Field K] [Fintype ι] {n t : ℕ}
    {P : Subgroup (Sn n)} {d : Parts K (Sn n) (lie K n) ι}
local notation "R" => GroupRing K t

/-- The rank in the smaller Lie ideal for a projective cover of any simple. -/
theorem local_rank (p : ℕ) [Fact p.Prime] [CharP K p]
    {T D : Type} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    [AddCommGroup D] [Module K D] [Module R D] [IsScalarTower K R D]
    [IsSimpleModule R D] {f : T →ₗ[R] D} (hf : Head.Cover f)
    (b : Parts K (Sn t) (lie K t) ι) :
    Fintype.card (b.Copies T) =
      finrank K (Algebra.lsmul K K D (omegaElement K t)).range :=
  Actual.lie_multiplicity hf (simple_split K p t D) b

/-- The multiplicity formula for actual catalogue entries, without
an extra hypothesis about the endomorphism ring. -/
theorem multiplicity (p : ℕ) [Fact p.Prime] [CharP K p] (a : Catalogue.ListAt t P d)
    {T D : Type} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    [AddCommGroup D] [Module K D] [Module R D] [IsScalarTower K R D]
    [IsSimpleModule R D] {f : T →ₗ[R] D} (hf : Head.Cover f) :
    Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
      finrank K (Algebra.lsmul K K D (omegaElement K t)).range :=
  a.multiplicity hf (simple_split K p t D)

/-- Every simple has such an entry-count formula for a cover
which is a submodule of the regular module. -/
theorem exists_rank (p : ℕ) [Fact p.Prime] [CharP K p] (a : Catalogue.ListAt t P d)
    (D : Type) [AddCommGroup D] [Module K D] [Module R D] [IsScalarTower K R D]
    [IsSimpleModule R D] :
    ∃ T : Submodule R R, Indecomposable R T ∧
      (∃ f : T →ₗ[R] D, Head.Cover f) ∧
      Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
        finrank K (Algebra.lsmul K K D (omegaElement K t)).range := by
  obtain ⟨T,hT,f,hf⟩ := Actual.exists_cover K (Sn t) D
  exact ⟨T,hT,⟨f,hf⟩,multiplicity p a hf⟩

end
end CommutingLifts.LieVertices.SplitSym
