module
public import CommutingLifts.LieVerticesDadeCap

/-!
# The affine Dade formula, including multiplicity one in the actual signed tensor product
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open Flags.Flat Flags.Flat.Shift

variable [Fintype G] {p : ℕ} [Fact p.Prime] (e : Source.Elementary G p)

open Space
variable (K : Type) [Field K] [CharP K p]

/-- For any ordering of all proper subgroups, take beta(j) tensor copies of
the augmentation kernel on the cosets for positive coefficients, and
the corresponding number of duals for negative coefficients. -/
theorem tensor_formula (l : List (Subgroup G)) (hl : l.Nodup)
    (hs : ∀ Q, Q ∈ l ↔ Q < ⊤) :
    EndoPermutation K (⊤ : Subgroup G) (word K p l).ρ.asModule ∧
    ∀ (ι : Type) [Fintype ι] (d : Parts K G (word K p l).ρ.asModule ι),
      Fintype.card (d.Occurs ⊤) = 1 ∧ ∀ i : d.Occurs ⊤,
        Nonempty (d.summand i.val ≃ₗ[MonoidAlgebra K G] e.affine K) := by
  have h : l.toFinset = factors p G := by ext Q; rw [List.mem_toFinset,hs,factor_iff e]
  exact cap_criterion e (height p G) (signed_word (K := K) e l hl h)

abbrev expression (K : Type) [Field K] (p : ℕ) (G : Type) [Group G] [Fintype G] :=
  (word K p (factors p G).toList).ρ.asModule

theorem source :
    EndoPermutation K (⊤ : Subgroup G) (expression K p G) ∧
    ∃ (ι : Type) (_ : Fintype ι) (d : Parts K G (expression K p G) ι) (i : d.Occurs ⊤),
      (∀ j : d.Occurs ⊤, j = i) ∧
      Nonempty (d.summand i.val ≃ₗ[MonoidAlgebra K G] e.affine K) := by
  have h : (factors p G).toList.toFinset = factors p G := by simp
  have m := signed_word (K := K) e _ (factors p G).nodup_toList h
  let : FiniteDimensional K (expression K p G) := m.finite
  obtain ⟨ι,fi,⟨d⟩⟩ := exists_parts (K := K) (G := G) (M := expression K p G)
  obtain ⟨h₁,h₂⟩ := cap_criterion e (height p G) m
  obtain ⟨hn,hi⟩ := h₂ ι d
  obtain ⟨i,hc⟩ := Fintype.card_eq_one_iff.mp hn
  exact ⟨h₁,ι,fi,d,i,hc,hi i⟩

end Dade

end LieVertices

end
end CommutingLifts
