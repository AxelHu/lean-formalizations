module

public import CommutingLifts.LieVerticesHigherTrivial

/-!
# Finite-dimensionality and the modular recurrence for the cohomology groups
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open Tensor Profile PowerSeries

variable {k G A : Type} [Field k] [Group G] [AddCommGroup A] [Module k A]

def dim (ρ : Rep k G A) (n : ℕ) := finrank k (GroupH ρ n)

variable [Finite G] [Module.Finite k A] (ρ : Rep k G A)

theorem finite (n : ℕ) : Module.Finite k (GroupH ρ n) := by
  let W := (Standard.model k G).window ρ n
  let : Module.Finite k W.mid.carrier :=
    inferInstanceAs (Module.Finite k (Standard.ix G (n+1) → A))
  change Module.Finite k (W.cycles ⧸ W.boundaries)
  infer_instance

theorem finite_slot (n : ℕ) : Module.Finite k (Slot.Family (groups ρ) 1 n) := by
  let (i : Slot 1 n) : Module.Finite k ((groups ρ) i.val).carrier := finite ρ i.val
  unfold Slot.Family
  infer_instance

theorem dim_slot (n : ℕ) :
    finrank k (Slot.Family (groups ρ) 1 n) = ∑ j ∈ range n, dim ρ j := by
  induction n with
  | zero =>
    rw [(Slot.low (groups ρ) (k := 1) (n := 0) (by decide)).finrank_eq]
    simp [Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    let : Module.Finite k ((groups ρ) n).carrier := finite ρ n
    let := finite_slot ρ n
    rw [(Slot.separate (groups ρ) n (k := 1) (by decide)).finrank_eq,
      Module.finrank_prod,ih,sum_range_succ,add_comm]
    rfl

end Series

end
end CommutingLifts.LieVertices.Higher
