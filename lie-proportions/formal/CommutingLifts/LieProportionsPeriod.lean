module
public import CommutingLifts.LieProportionsCoefficients

/-!
# Removing proper powers of arbitrary degree strings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Series

open Radius

abbrev Word (n : ℕ) := Σ l : Fin n, Fin (l.val+1) → Fin n

variable {n : ℕ}

def string (w : Word n) : List (Fin n) := List.ofFn w.2

theorem string_injective : Function.Injective (string (n := n)) := by
  rintro ⟨l,u⟩ ⟨k,v⟩ e
  have h := congrArg List.length e
  simp only [string, List.length_ofFn, Nat.succ_inj] at h
  obtain rfl := Fin.ext h
  have he : u = v := List.ofFn_injective e
  rw [he]

def cyclicMass (u : ℕ → ℝ) (w : Word n) : ℝ :=
  (if n = indexSum w.2 then mass u w.2 else 0) / ((w.1.val : ℝ)+1)

theorem cyclic_total (u : ℕ → ℝ) (n : ℕ) :
    cost (shifted u) n = ∑ w : Word n, cyclicMass u w := by
  rw [cost_level _ (shifted_const _), ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  simp only [coeff_words, cyclicMass, div_eq_mul_inv, sum_mul]

abbrev Root (n : ℕ) := Fin n × Word n

def expand (b : Root n) : List (Fin n) :=
  (List.replicate (b.1.val+2) (string b.2)).flatten

def periodic (w : Word n) : Prop := ∃ b : Root n, string w = expand b

def rootMass (u : ℕ → ℝ) (b : Root n) : ℝ := mass u b.2.2 ^ (b.1.val+2)

theorem mass_list (u : ℕ → ℝ) (w : Word n) :
    ((string w).map (fun i : Fin n => u i)).prod = mass u w.2 := by
  rw [string, List.map_ofFn, List.prod_ofFn]
  rfl

theorem mass_expand (u : ℕ → ℝ) (w : Word n) (b : Root n) (h : string w = expand b) :
    mass u w.2 = rootMass u b := by
  rw [← mass_list u w, h, expand, List.map_flatten, List.map_replicate, List.prod_flatten,
    List.map_replicate, List.prod_replicate, mass_list]
  rfl

theorem cyclic_le {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (w : Word n) :
    cyclicMass u w ≤ mass u w.2 := by
  unfold cyclicMass
  split
  · exact div_le_self (mass_nn hu _) (by simp)
  · rw [zero_div]
    exact mass_nn hu _

theorem proper_powers {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    (∑ w : {w : Word n // periodic w}, cyclicMass u w.val) ≤ ∑ b : Root n, rootMass u b := by
  let chooseRoot (w : {w : Word n // periodic w}) := Classical.choose w.property
  have he (w : {w : Word n // periodic w}) : string w.val = expand (chooseRoot w) :=
    Classical.choose_spec w.property
  refine sum_le_sum_of_injOn chooseRoot ?_ (subset_univ _) ?_ ?_
  · intro x _ y _ h
    apply Subtype.ext
    apply string_injective
    rw [he x, he y, h]
  · intro w _
    exact (cyclic_le hu w.val).trans_eq (mass_expand u w.val (chooseRoot w) (he w))
  · exact fun b _ _ => pow_nonneg (mass_nn hu b.2.2) _

def kept (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ w : {w : Word n // ¬periodic w}, cyclicMass u w.val

theorem kept_estimate (m p n : ℕ) :
    cost (shifted (letter m p)) n ≤ kept (letter m p) n +
      ∑ k ∈ range n, ∑ l ∈ range n, allWords m p n k l := by
  rw [cyclic_total, ← Fintype.sum_subtype_add_sum_subtype periodic, add_comm]
  refine add_le_add le_rfl ((proper_powers (letter_nn m p) n).trans_eq ?_)
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  rfl

end Series

end LieProportions

end
end CommutingLifts
