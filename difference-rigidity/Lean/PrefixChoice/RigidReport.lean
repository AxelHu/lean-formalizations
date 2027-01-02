module
public import PrefixChoice.RigidLetter

/-!
# One projected posterior step with a variable set of offered letters
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open PrefixChoice.Trade.Route

namespace Trial

variable {A S : Type} {m n : ℕ}

/-- The state includes the unreported component. Real steps
have a changing input alphabet and an unknown number of replies. -/
structure Test (A S : Type) (m : ℕ) where
  menu : Finset A
  ask : A
  want : A
  valid : ask ∈ menu
  choices : S → A → Finset A
  limit : ∀ s a, #(choices s a) ≤ m
  stay : ∀ s a, a ∈ menu → a ∈ choices s a
  next : S → A → A → S
  loop : ∀ s a, next s a a = s

abbrev Report (A : Type) (m : ℕ) := A × A × (Fin m → A)

namespace Test

variable (D : Test A S m)

def succeeds (s : S) : Prop := D.want ∈ D.choices s D.ask

def signal (r : Report A m) : ℚ :=
  if r.1 = D.ask ∧ r.2.1 = D.want then (#D.menu : ℚ) * correction D.ask r.2.2 else 0

def move (s : S) (r : Report A m) : S := D.next s r.1 r.2.1

/-- Probability of the displayed triple, before changing state. -/
def likelihood (s : S) (r : Report A m) : ℚ :=
  let B := D.choices s r.1
  if r.1 ∈ D.menu ∧ r.2.1 ∈ B ∧ r.2.2 ∈ samples B m then
    1 / ((#D.menu : ℚ) * (#B : ℚ)^(m+1))
  else 0

theorem scored (s : S) (c : Fin m → A) :
    D.likelihood s (D.ask,D.want,c) * D.signal (D.ask,D.want,c) =
      if D.succeeds s ∧ c ∈ samples (D.choices s D.ask) m then
        correction D.ask c * ((#(D.choices s D.ask) : ℚ)^(m+1))⁻¹ else 0 := by
  have hn : (#D.menu : ℚ) ≠ 0 := by
    have ht := card_pos.mpr (show D.menu.Nonempty from ⟨_,D.valid⟩)
    positivity
  simp only [likelihood,signal,succeeds,D.valid,true_and,ite_true]
  split
  · rename_i h
    simp only [h,true_and,ite_true]
    rw [one_div,mul_inv,mul_mul_mul_comm,inv_mul_cancel₀ hn,one_mul,mul_comm]
  rename_i h
  simp [h]

theorem sum_scored [Fintype A] (s : S) :
    ∑ c, D.likelihood s (D.ask,D.want,c) * D.signal (D.ask,D.want,c) =
      if D.succeeds s then 1 else 0 := by
  simp_rw [D.scored]
  by_cases h : D.succeeds s
  · simp only [h,true_and,ite_true]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,← div_eq_mul_inv]
    exact unbiased (D.stay s _ D.valid) (D.limit s _)
  simp [h]

theorem posterior [Fintype A] (s : S) (L : S → ℚ) :
    ∑ r, D.likelihood s r * D.signal r * L (D.move s r) =
      if D.succeeds s then L (D.next s D.ask D.want) else 0 := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem D.ask (mem_univ _)]
  · rw [Fintype.sum_prod_type,sum_eq_single_of_mem D.want (mem_univ _)]
    · simp only [move]
      rw [← sum_mul,D.sum_scored]
      split <;> simp
    intro b _ hb
    simp [signal,hb]
  intro a _ ha
  simp [signal,ha]

end Test

end Trial

end PrefixChoice.Rigid
