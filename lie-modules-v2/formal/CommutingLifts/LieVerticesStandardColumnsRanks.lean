module

public import CommutingLifts.LieVerticesStandardColumnsFull
public import CommutingLifts.LieVerticesPolytabloidMultiplicity

/-!
# Dimension and Dynkin rank on the standard integer columns
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Actual Dynkin
open Flags.Partition
open _root_.CommutingLifts.LieVertices.Small
open scoped Matrix
open scoped Classical

namespace Tableau

variable {K ι : Type} [Field K] [Fintype ι] {n m : ℕ} (t : Tableau n)

abbrev standardB (K : Type) [Field K] := t.B K t.standardColumns

abbrev standardZ := t.integralB t.standardColumns

theorem standard_dimension (K : Type) [Field K] (hw : Antitone t.width) :
    ((t.standardB K)ᵀ * t.standardB K).rank = finrank K (t.SimpleQuot K) :=
  t.dimension K (t.full_standard K hw)

theorem standard_dynkin_rank (K : Type) [Field K] (hw : Antitone t.width) :
    ((t.standardB K)ᵀ * t.W K * t.standardB K).rank =
      finrank K (Algebra.lsmul K K (t.SimpleQuot K) (omegaElement K n)).range :=
  t.dynkin_rank K (t.full_standard K hw)

variable (p : ℕ) [Fact p.Prime] [CharP K p] {P : Subgroup (Sn m)}
  {d : Parts K (Sn m) (lie K m) ι}

local notation "R" => GroupRing K n

theorem standard_multiplicity (hw : Antitone t.width) (h : t.Regular p)
    (a : Catalogue.ListAt n P d)
    {T : Type} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    {q : T →ₗ[R] t.SimpleQuot K} (hq : Head.Cover q) :
    Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
      ((t.standardB K)ᵀ * t.W K * t.standardB K).rank :=
  t.regular_multiplicity p h (t.full_standard K hw) a hq

theorem standard_ranks (hw : Antitone t.width) (h : t.Regular p)
    (a : Catalogue.ListAt n P d) :
    IsSimpleModule R (t.SimpleQuot K) ∧
    ((t.standardB K)ᵀ * t.standardB K).rank = finrank K (t.SimpleQuot K) ∧
    ∃ T : Submodule R R, Indecomposable R T ∧
      (∃ q : T →ₗ[R] t.SimpleQuot K, Head.Cover q) ∧
      Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
        ((t.standardB K)ᵀ * t.W K * t.standardB K).rank :=
  t.exact_ranks p h (t.full_standard K hw) a

theorem standard_integral_ranks (hw : Antitone t.width) (h : t.Regular p)
    (a : Catalogue.ListAt n P d) :
    IsSimpleModule R (t.SimpleQuot K) ∧
    ((t.standardZᵀ * t.standardZ).map (Int.castRingHom K)).rank =
      finrank K (t.SimpleQuot K) ∧
    ∃ T : Submodule R R, Indecomposable R T ∧
      (∃ q : T →ₗ[R] t.SimpleQuot K, Head.Cover q) ∧
      Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
        ((t.standardZᵀ * t.integralW * t.standardZ).map (Int.castRingHom K)).rank :=
  t.integral_ranks p h (t.full_standard K hw) a

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
