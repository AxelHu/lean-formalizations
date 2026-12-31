module
public import CommutingLifts.LieVerticesLabelsClasses
public import CommutingLifts.LieVerticesSmallPairs

/-!
# A bound for modular traces and a separating coefficient for each simple module.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Dynkin
namespace Labels

variable {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
local notation "R" => GroupRing K n

variable {D : Type} [AddCommGroup D] [Module K D] [Module (GroupRing K n) D]
    [IsScalarTower K (GroupRing K n) D] [IsSimpleModule (GroupRing K n) D]

omit [CharP K p] in
theorem forms_bound : finrank K (forms K p n) ≤ Fintype.card (Shapes n p) := by
  have h := LinearMap.finrank_le_finrank_of_injective (read_injective (K := K) (p := p) (n := n))
  rw [finrank_pi,Small.letter_card] at h
  simpa only [Classes,Shapes,Fintype.card_coe,
    Nat.Partition.card_restricted_eq_card_countRestricted _ (Fact.out : Nat.Prime p).pos] using h

include n in
omit [Fact p.Prime] [CharP K p] in
theorem simple_dim : FiniteDimensional K D := by
  let : FiniteDimensional K R := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  obtain ⟨v,hv⟩ := @exists_ne D (IsSimpleModule.nontrivial R D) 0
  let f := LinearMap.toSpanSingleton R D v
  have hn : f ≠ 0 := fun e => hv ((one_smul R v).symm.trans (LinearMap.congr_fun e 1))
  have hs := LinearMap.surjective_of_ne_zero hn
  exact Module.Finite.of_surjective (f.restrictScalars K) hs

def point (p : ℕ) (a : GroupRing K n) : forms K p n →ₗ[K] K where
  toFun v := v.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem selector [FiniteDimensional K D] :
    ∃ a : R, point p a (form K p n D) = 1 ∧
      ∀ {V : Type} [AddCommGroup V] [Module K V] [Module (GroupRing K n) V]
        [IsScalarTower K (GroupRing K n) V] [IsSimpleModule (GroupRing K n) V]
        [FiniteDimensional K V], ¬Nonempty (D ≃ₗ[R] V) → point p a (form K p n V) = 0 := by
  let : FiniteDimensional K R := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  obtain ⟨ι,fi,⟨d⟩⟩ := exists_parts (K := K) (G := Sn n) (M := R)
  obtain ⟨j,f,h⟩ := d.find_cover D
  exact ⟨marker (d.summandRet j),unit_trace h (d.summandRet j) p,
    fun h' => other_trace h (d.summandRet j) h'⟩

end Labels

end LieVertices

end
end CommutingLifts
