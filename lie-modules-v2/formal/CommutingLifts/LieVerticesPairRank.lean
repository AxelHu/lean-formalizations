module
public import CommutingLifts.LieVerticesLower

/-!
# A canonical label and its exact projective multiplicity in degree m
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual.Model

open Module

variable {K G M H ι : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype ι]
    [Group H] [Fintype H] [Fintype (Weyl P)]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (q : Fibre.Section (Weyl P) H) (hq : q.Elementary p) (w : MonoidAlgebra K H)

local notation "R" => MonoidAlgebra K H

variable (c : Model K P M (Submodule.span (MonoidAlgebra K (Weyl P)) {q.up K w}))
    (d : Parts K G M ι) {κ : ι → Type} [∀ i, Fintype (κ i)]
    (s : ∀ i, Decomposition (localize P (d.p i)) (κ i))
    [StablePowers (Module.End K M)]

variable (T : Type) [AddCommGroup T] [Module (MonoidAlgebra K H) T]

omit [StablePowers (End K M)] in
include hq in
theorem reduced_rank [FiniteDimensional K M] [Module K T] [IsScalarTower K R T]
    {D : Type} [AddCommGroup D] [Module K D] [Module R D] [IsScalarTower K R D]
    [IsSimpleModule R D] {f : T →ₗ[R] D} (hf : Head.Cover f)
    (split : ∀ h : End R D, ∃ a : K, ∀ y, h y = a • y) :
    Fintype.card (Labeled q w c d T) = finrank K (Algebra.lsmul K K D w).range := by
  let : Projective R T := hf.projective
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let B := MonoidAlgebra K (Weyl P)
  let Y := Submodule.span B {q.up K w}
  let : FiniteDimensional K B := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  let : FiniteDimensional K Y :=
    Module.Finite.of_injective (Y.subtype.restrictScalars K) Y.subtype_injective
  obtain ⟨κ,fκ,⟨s⟩⟩ := c.refinement d
  rw [← Fintype.card_congr (label_count q hq w c d s T)]
  exact Parts.principal_rank hf split w (small q hq w c d s)

end Actual.Model

namespace Word.Frame

open Dynkin Actual Equiv

variable {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n} (F : Frame P z m)

open Module

variable {K ι : Type} [Field K] [CharP K 2] [Fintype ι] (d : Parts K (Sn n) (lie K n) ι)

local notation "A" => GroupRing K n
local notation "R" => GroupRing K m

def pair_label (i : ι) : Submodule R (lie K m) :=
  Model.lower F.quotient (omegaElement K m) (F.comparison K) d i

theorem at_pair (i : d.Occurs P) :
    Indecomposable R (F.pair_label d i.val) ∧ Projective R (F.pair_label d i.val) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  exact ⟨Model.lower_indecomp F.quotient F.elementary (omegaElement K m) (F.comparison K) d i,
    Model.lower_projective F.quotient F.elementary (omegaElement K m) (F.comparison K) d i⟩

theorem pair_rank {T D : Type} [AddCommGroup T] [Module K T] [Module R T]
    [IsScalarTower K R T] [AddCommGroup D] [Module K D] [Module R D] [IsScalarTower K R D]
    [IsSimpleModule R D] {f : T →ₗ[R] D} (hf : Head.Cover f)
    (split : ∀ h : End R D, ∃ a : K, ∀ y, h y = a • y) :
    Fintype.card {i : d.Occurs P // Nonempty (F.pair_label d i.val ≃ₗ[R] T)} =
      finrank K (Algebra.lsmul K K D (omegaElement K m)).range := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : Fintype (Weyl P) := Fintype.ofFinite _
  exact Model.reduced_rank F.quotient F.elementary (omegaElement K m) (F.comparison K) d T hf split

theorem pair_label_iff (i j : d.Occurs P) :
    Nonempty (F.pair_label d i.val ≃ₗ[R] F.pair_label d j.val) ↔
      Nonempty (d.summand i.val ≃ₗ[A] d.summand j.val) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let := F.target_finite K
  let c := F.comparison K
  let w := omegaElement K m
  obtain ⟨κ,fκ,⟨s⟩⟩ := c.refinement d
  let b := Model.descent F.quotient F.elementary w c d s
  obtain ⟨x,rfl⟩ := b.surjective i
  obtain ⟨y,rfl⟩ := b.surjective j
  have h := Model.descent_same F.quotient F.elementary w c d s x y
  rw [Model.lower_eq F.quotient F.elementary w c d s x,
    Model.lower_eq F.quotient F.elementary w c d s y] at h
  exact h

end Word.Frame

end LieVertices

end
end CommutingLifts
