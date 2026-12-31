module
public import CommutingLifts.LieVerticesGreenTwoInductions

/-!
# Restriction of the whole normalizer induction is a sum of translation sources.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green
variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "B" => Ambient K G M P S

variable (A : InducedCorner.Data K P H S D T) (h : H ≤ NormGroup P)

def CopiesOn (K : Type) [Field K] (P : Subgroup G) (S V : Type)
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K (N P)) V] : Prop :=
  ∃ m : ℕ, ∃ f : V ≃ₗ[K] (Fin m → S), ∀ p : P, ∀ x : V,
    f (MonoidAlgebra.of K (N P) (Subgroup.inclusion Subgroup.le_normalizer p) • x) =
      MonoidAlgebra.of K P p • f x

variable [Fintype G] [Fintype D] [DecidableEq D]

omit [Fintype G] [Fintype D] [DecidableEq D] in
theorem to_function (g : G) (v : (inducedRep K P S).asModule) :
    (inducedRep K P S).asModuleEquiv (MonoidAlgebra.of K G g • v) =
      shift g ((inducedRep K P S).asModuleEquiv v) :=
  Source.equiv_apply K _ _ _

omit [Fintype G] in
theorem recover_rank :
    finrank K (localInduced A h).asModule = finrank K (A.localProj h).range :=
  (localInduced A h).asModuleEquiv.finrank_eq.trans (A.localRangeEquiv h).finrank_eq.symm

theorem on_translation (hs : InducedCorner.ConjugacyStable K S (N := NormGroup P) le_rfl) :
    CopiesOn K P S (localInduced A h).asModule := by
  let J₁ := ((N P ⧸ H.subgroupOf (N P)) × Fin (finrank K T))
  let κ : J₁ ≃ Fin (Fintype.card J₁) := Fintype.equivFin _
  let x := (localInduced A h).asModuleEquiv
  let z := ((LinearEquiv.curry K S (N P ⧸ H.subgroupOf (N P)) (Fin (finrank K T))).symm).trans
    (LinearEquiv.funCongrLeft K S κ.symm)
  let u := x.trans (A.localRangeEquiv h).symm
  refine ⟨_,(u.trans (A.copies h le_rfl hs)).trans z,?_⟩
  intro p v
  let g := Subgroup.inclusion (A.le.trans h) p
  have hv : u (MonoidAlgebra.of K (N P) g • v) = A.localShift h g (u v) := by
    have hv₁ := to_function (K := K) (P := H.subgroupOf (N P))
      (S := (A.localRep h).asModule) g v
    have hv₂ := (congrArg (A.localRangeEquiv h).symm hv₁).trans
      (A.localRangeEquiv_symm_shift h g (x v))
    apply hv₂
  change z (A.copies h le_rfl hs (u (MonoidAlgebra.of K (N P) g • v))) = _
  rw [hv,A.copies_shift h le_rfl hs p]
  rfl

end Green

end LieVertices

end
end CommutingLifts
