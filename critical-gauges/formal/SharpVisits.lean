import SharpRenew

/-!
## Deterministic return identities

All visits to the identity coset are enumerated, and the original
operators are read in exactly the same chronological order through a return.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G : Type*} [Group G] {q : I → G}

def times (q : I → G) (u : ℕ → I) (n : ℕ) :=
  ∑ i ∈ range n, firstReturn q ((advance q)^[i] u)

theorem times_zero (q : I → G) (u : ℕ → I) : times q u 0 = 0 := by
  simp [times]

theorem times_succ (q : I → G) (u : ℕ → I) (n : ℕ) :
    times q u (n+1) = times q u n + firstReturn q ((advance q)^[n] u) :=
  sum_range_succ _ _

theorem times_start (q : I → G) (u : ℕ → I) (n : ℕ) :
    times q u (n+1) = firstReturn q u + times q (advance q u) n := by
  rw [times,sum_range_succ',add_comm]
  rfl

theorem iterate_rest (q : I → G) (u : ℕ → I) (n : ℕ) :
    (advance q)^[n] u = rest (times q u n) u := by
  induction n with
  | zero => rw [times_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',times_succ,rest_add,← ih]
    rfl

theorem complete (q : I → G) (u : ℕ → I) :
    CompleteReturns q u (times q u) := by
  intro n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    intro eq
    by_cases zero : n = 0
    · exact ⟨0,(times_zero _ _).trans zero.symm⟩
    obtain ⟨pos,le⟩ := first_min (q := q) (u := u) (k := n) ⟨Nat.pos_of_ne_zero zero,eq⟩
    have rem : state q (readWord (advance q u) (n - firstReturn q u)) = 1 := by
      conv at eq => enter [1,2,2]; rw [← Nat.add_sub_of_le le]
      rw [read_split,state_append,(first_hit pos).2,mul_one] at eq
      exact eq
    obtain ⟨m,hm⟩ := ih (n - firstReturn q u) (by omega) (advance q u) rem
    exact ⟨m+1,by rw [times_start,hm,Nat.add_sub_of_le le]⟩

theorem time_diff (q : I → G) (u : ℕ → I) (n : ℕ) :
    times q u (n+1) - times q u n = firstReturn q ((advance q)^[n] u) := by
  rw [times_succ,Nat.add_sub_cancel_left]

theorem budget_eq (q : I → G) (m : I → ℝ) (u : ℕ → I) (n : ℕ) :
    budget (m ∘ u) (times q u) n =
      stopped m (firstReturn q) ((advance q)^[n] u) := by
  rw [budget,time_diff,charge,stopped,iterate_rest]
  exact sum_congr rfl fun i _ => by rw [Function.comp_apply,rest,Nat.add_comm]

theorem word_shift (u : ℕ → I) (n k : ℕ) :
    (List.range' n k).map u = readWord (rest n u) k := by
  apply List.ext_getElem
  · simp [read_length]
  · intro i hi hj
    simp [readWord,rest,Nat.add_comm]

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {A : D → V →L[ℝ] V}

theorem read_returns {u : ℕ → I} {r : ℕ → D}
    (val : ∀ n, A (r n) = prodOp T
      (readWord ((advance q)^[n] u) (firstReturn q ((advance q)^[n] u)))) :
    Returns (T ∘ u) (A ∘ r) (times q u) := by
  intro n
  rw [Function.comp_apply,val,time_diff,block,prod_map,word_shift,iterate_rest]

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]

theorem times_increasing (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    ∀ᵐ u ∂iid p, StrictMono (times q u) := by
  have all := ae_all_iff.mpr (fun i : ℕ =>
    ((advance_law hq p).iterate i).quasiMeasurePreserving.ae (returns_ae hq p))
  filter_upwards [all] with u hu
  apply strictMono_nat_of_lt_succ
  intro n
  rw [times_succ]
  exact Nat.lt_add_of_pos_right (hu n)

end FlagRecovery.Barrier.Passage.Sharp
end
