module
public import PrefixChoice.TradeTelescope

/-!
# Integrating the size estimator against genuine posterior replicates
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable {m : ℕ}

def tap (a : U) (j : ℕ) (i : Fin m) (x : U) : ℚ :=
  if i.val < j then 1 - (if x = a then ((i.val + 1 : ℕ) : ℚ) else 0) else 1

def correction (a : U) (c : Fin m → U) : ℚ :=
  ∑ j ∈ range m, ((j+1 : ℕ) : ℚ) * ∏ i, tap a j i (c i)

def samples (D : Finset U) (m : ℕ) := Fintype.piFinset (fun _ : Fin m => D)

variable {D : Finset U} {a : U}

theorem tap_sum (ha : a ∈ D) (j : ℕ) (i : Fin m) :
    ∑ x ∈ D, tap a j i x = charge j i.val #D := by
  by_cases h : i.val < j
  · simp only [tap,h,ite_true,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      charge,ite_true,sum_ite_eq',ha]
  simp [tap,h,charge]

theorem segment_sum (ha : a ∈ D) (j : ℕ) :
    (∑ c ∈ samples D m, ∏ i, tap a j i (c i)) = leftover m j #D := by
  rw [samples,sum_prod_piFinset D (tap a j)]
  exact prod_congr rfl (fun i _ => tap_sum ha j i)

theorem integrate (ha : a ∈ D) (hd : #D ≤ m) :
    ∑ c ∈ samples D m, correction a c = (#D : ℚ) * (#D : ℚ)^m := by
  unfold correction
  rw [sum_comm]
  apply Eq.trans _ (telescope (card_pos.mpr (show D.Nonempty from ⟨a,ha⟩)) hd)
  refine sum_congr rfl ?_
  intro j _
  rw [← mul_sum,segment_sum ha]

/-- This estimator needs no knowledge of the posterior size.
It only compares the independent observations with the current letter. -/
theorem unbiased (ha : a ∈ D) (hd : #D ≤ m) :
    (∑ c ∈ samples D m, correction a c) / (#D : ℚ)^(m+1) = 1 := by
  have hn := card_pos.mpr (show D.Nonempty from ⟨a,ha⟩)
  rw [integrate ha hd,← pow_succ',div_self]
  positivity

end Route

end PrefixChoice.Trade
