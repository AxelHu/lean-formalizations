module
public import CommutingLifts.LieProportionsFraction
public import Mathlib.Data.Sym.Card

/-!
# Indexing the Lazard generators by marked multisets and elimination chains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Generators

open Series Radius

/-- One choice per multiset is left unmarked. All other markings index the
    support-size-minus-one copies in the derived generator space. -/
abbrev Markings (m k : ℕ) := Fin (m+2) × Sym (Fin (m+2)) k

def forget (m k : ℕ) (x : Markings m k) := Sym.cons x.1 x.2

theorem onto (m k : ℕ) : Function.Surjective (forget m k) := by
  intro x
  obtain ⟨i,t,h⟩ := Sym.exists_eq_cons_of_succ x
  exact ⟨(i,t),h.symm⟩

def unmarked (m k : ℕ) := Function.surjInv (onto m k)

abbrev Derived (m k : ℕ) := {x : Markings m k // x ∉ Set.range (unmarked m k)}

theorem split_marks (m k : ℕ) : Fintype.card (Sym (Fin (m+2)) (k+1)) +
    Fintype.card (Derived m k) = Fintype.card (Markings m k) := by
  let e := Equiv.ofInjective (unmarked m k) (Function.injective_surjInv (onto m k))
  rw [Fintype.card_congr e, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun x => x ∈ Set.range (unmarked m k)))

theorem sym_card (m k : ℕ) : (Fintype.card (Sym (Fin (m+2)) k) : ℝ) = sym m k := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, sym, show m+2+k-1 = k+(m+1) by omega]

theorem derived_card (m k : ℕ) : (Fintype.card (Derived m k) : ℝ) = derived m k := by
  have h := congrArg (Nat.cast (R := ℝ)) (split_marks m k)
  rw [Nat.cast_add, sym_card, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sym_card,
    Nat.cast_add, Nat.cast_ofNat] at h
  unfold derived size
  linarith

abbrev Yes (m p k : ℕ) := {_x : Derived m k // ¬p ∣ k+1}
abbrev No (m p k : ℕ) := {_x : Derived m k // p ∣ k+1}

theorem yes_card (m p k : ℕ) :
    (Fintype.card (Yes m p k) : ℝ) = if p ∣ k+1 then 0 else derived m k := by
  unfold Yes
  rw [Fintype.card_subtype,← derived_card]
  by_cases h : p ∣ k+1 <;> simp [h]

theorem no_card (m p k : ℕ) :
    (Fintype.card (No m p k) : ℝ) = if p ∣ k+1 then derived m k else 0 := by
  unfold No
  rw [Fintype.card_subtype,← derived_card]
  by_cases h : p ∣ k+1 <;> simp [h]

/-- Read the eliminated letters from the outside to the inside. Index k is degree k+1. -/
def Chain (m p k : ℕ) : Type :=
  Yes m p k ⊕ (Σ j : Fin k, No m p j × Chain m p (k-1-j.val))
termination_by k
decreasing_by omega

instance finiteChain (m p k : ℕ) : Finite (Chain m p k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have : ∀ j : Fin k, Finite (Chain m p (k-1-j.val)) := fun j => ih _ (by omega)
    rw [Chain]
    infer_instance

instance chainType (m p k : ℕ) : Fintype (Chain m p k) := Fintype.ofFinite _

theorem chain_card (m p k : ℕ) :
    (Fintype.card (Chain m p k) : ℝ) = generator m p k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have e : Chain m p k ≃ (Yes m p k ⊕ (Σ j : Fin k, No m p j × Chain m p (k-1-j.val))) :=
      Equiv.cast (Chain.eq_1 m p k)
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sigma, Nat.cast_add,
      Nat.cast_sum, yes_card, generator_rule, ← Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Fintype.card_prod,Nat.cast_mul,no_card,ih _ (by omega)]

end Generators

end LieProportions

end
end CommutingLifts
