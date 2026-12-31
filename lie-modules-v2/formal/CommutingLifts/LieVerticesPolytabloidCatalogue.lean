module

public import CommutingLifts.LieVerticesPolytabloidRanks
public import CommutingLifts.LieVerticesSplitSymActual

/-!
# The actual projective multiplicities read from the paired matrix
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
  {n m : ℕ} (t : Tableau n) {f : I → Sn n}
  (p : ℕ) [Fact p.Prime] [CharP K p] {P : Subgroup (Sn m)}
  {d : Parts K (Sn m) (lie K m) ι}

local notation "R" => GroupRing K n

include p

/-- The rank counts copies of a cover inside the smaller Lie module. -/
theorem local_rank (hf : t.Full K f) (h : 0 < ((t.B K f)ᵀ * t.B K f).rank)
    {T : Type} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    {q : T →ₗ[R] t.SimpleQuot K} (hq : Head.Cover q)
    (b : Parts K (Sn n) (lie K n) ι) :
    Fintype.card (b.Copies T) = ((t.B K f)ᵀ * t.W K * t.B K f).rank := by
  let _ := t.simple_of_gram K hf h
  exact (SplitSym.local_rank p hq b).trans (t.dynkin_rank K hf).symm

/-- The same matrix counts actual entries in a vertex catalogue. -/
theorem multiplicity (hf : t.Full K f) (h : 0 < ((t.B K f)ᵀ * t.B K f).rank)
    (a : Catalogue.ListAt n P d)
    {T : Type} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    {q : T →ₗ[R] t.SimpleQuot K} (hq : Head.Cover q) :
    Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
      ((t.B K f)ᵀ * t.W K * t.B K f).rank := by
  let _ := t.simple_of_gram K hf h
  exact (SplitSym.multiplicity p a hq).trans (t.dynkin_rank K hf).symm

/-- No cover or splitting-field hypothesis is needed to obtain a counting witness. -/
theorem exists_rank (hf : t.Full K f) (h : 0 < ((t.B K f)ᵀ * t.B K f).rank)
    (a : Catalogue.ListAt n P d) :
    ∃ T : Submodule R R, Indecomposable R T ∧
      (∃ q : T →ₗ[R] t.SimpleQuot K, Head.Cover q) ∧
      Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
        ((t.B K f)ᵀ * t.W K * t.B K f).rank := by
  let _ := t.simple_of_gram K hf h
  rw [t.dynkin_rank K hf]
  exact SplitSym.exists_rank p a (t.SimpleQuot K)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
