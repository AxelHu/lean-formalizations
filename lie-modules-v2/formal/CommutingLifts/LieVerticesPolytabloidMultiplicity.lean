module

public import CommutingLifts.LieVerticesPolytabloidCatalogue
public import CommutingLifts.LieVerticesPolytabloidSingular
public import CommutingLifts.LieVerticesPolytabloidSwapTest
public import CommutingLifts.LieVerticesPolytabloidIntegral

/-!
# Exact dimension and multiplicity from the signed matrices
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

variable {K ι I : Type} [Field K] [Fintype ι] [Fintype I]
  {n m : ℕ} (t : Tableau n) (p : ℕ) [Fact p.Prime] [CharP K p]
  {f : I → Sn n} {P : Subgroup (Sn m)}
  {d : Parts K (Sn m) (lie K m) ι}

local notation "R" => GroupRing K n

theorem regular_local_rank (h : t.Regular p) (hf : t.Full K f)
    {T : Type} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    {q : T →ₗ[R] t.SimpleQuot K} (hq : Head.Cover q)
    (b : Parts K (Sn n) (lie K n) ι) :
    Fintype.card (b.Copies T) = ((t.B K f)ᵀ * t.W K * t.B K f).rank :=
  t.local_rank p hf (t.regular_gram K p h hf) hq b

theorem regular_multiplicity (h : t.Regular p) (hf : t.Full K f)
    (a : Catalogue.ListAt n P d)
    {T : Type} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    {q : T →ₗ[R] t.SimpleQuot K} (hq : Head.Cover q) :
    Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
      ((t.B K f)ᵀ * t.W K * t.B K f).rank :=
  t.multiplicity p hf (t.regular_gram K p h hf) a hq

/-- The two exact calculations for any spanning family of fillings.
The cover is constructed, and no splitting-field assumption is needed. -/
theorem exact_ranks (h : t.Regular p) (hf : t.Full K f) (a : Catalogue.ListAt n P d) :
    IsSimpleModule R (t.SimpleQuot K) ∧
    ((t.B K f)ᵀ * t.B K f).rank = finrank K (t.SimpleQuot K) ∧
    ∃ T : Submodule R R, Indecomposable R T ∧
      (∃ q : T →ₗ[R] t.SimpleQuot K, Head.Cover q) ∧
      Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
        ((t.B K f)ᵀ * t.W K * t.B K f).rank :=
  ⟨t.regular_simple K p h, t.dimension K hf,
    t.exists_rank p hf (t.regular_gram K p h hf) a⟩

/-- The full orbit requires neither an external spanning theorem
nor a test of positivity of the Gram rank. -/
theorem all_ranks (h : t.Regular p) (a : Catalogue.ListAt n P d) :
    IsSimpleModule R (t.SimpleQuot K) ∧
    ((t.B K id)ᵀ * t.B K id).rank = finrank K (t.SimpleQuot K) ∧
    ∃ T : Submodule R R, Indecomposable R T ∧
      (∃ q : T →ₗ[R] t.SimpleQuot K, Head.Cover q) ∧
      Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
        ((t.B K id)ᵀ * t.W K * t.B K id).rank :=
  t.exact_ranks p h (t.full_all K) a

/-- Reduction may be performed after forming both integer matrix products. -/
theorem integral_ranks (h : t.Regular p) (hf : t.Full K f) (a : Catalogue.ListAt n P d) :
    IsSimpleModule R (t.SimpleQuot K) ∧
    (((t.integralB f)ᵀ * t.integralB f).map (Int.castRingHom K)).rank =
      finrank K (t.SimpleQuot K) ∧
    ∃ T : Submodule R R, Indecomposable R T ∧
      (∃ q : T →ₗ[R] t.SimpleQuot K, Head.Cover q) ∧
      Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
        (((t.integralB f)ᵀ * t.integralW * t.integralB f).map (Int.castRingHom K)).rank := by
  rw [t.reduce_gram, t.reduce_paired]
  exact t.exact_ranks p h hf a

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
