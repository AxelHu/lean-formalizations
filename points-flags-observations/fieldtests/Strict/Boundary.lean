import Strict.Annuli
import Strict.Exhaustion
import MaskedProducts

/-! Volume A, §8.7. Closing the argument with genuine finite masks.
All entropy quantities below are in nats. The tree entropy estimate and
the geometric construction of the tests are separate inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Barrier.Address
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask

namespace ExactA.Strict

variable {A M G Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace M] [MeasurableSpace G] [Group G] [StandardBorelSpace G]
  {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {m : A → M}

/-- Use one member of E as the blank. This does not collide with
an unmasked letter, and works on an arbitrary standard Borel alphabet. -/
def blank (E : Set A) (x : A) (a : A) : A := by
  classical
  exact if a ∈ E then x else a

/-- A subsequence for each fixed E suffices. The product length may
depend on both the mask and the accuracy. -/
def FiniteMaskBound (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (s : ℝ) : Prop :=
  ∀ (E : Set A), E.Finite → E.Nonempty → (∀ a ∈ E, 0 < p {a}) →
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ E, ∃ n : ℕ, 0 < n ∧
      walk_entropy p L (augment m (blank E x)) n ≤ n • ENNReal.ofReal (s+ε)

omit [Nonempty A] in
theorem walk_of_finite_masks {s : ℝ}
    (hc : ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, a ∈ t)
    (hf : FiniteMaskBound p L m s) : WalkBounds p L m A s := by
  classical
  intro δ hδ
  obtain ⟨E, hE, hne, hpos, hs⟩ := finite_atoms hc δ hδ
  obtain ⟨x, _, n, hn, he⟩ := hf E hE hne hpos δ hδ
  refine ⟨blank E x, Eᶜ, n, ?_, hE.measurableSet.compl, ?_, hs, hn, he⟩
  · exact Measurable.ite hE.measurableSet measurable_const measurable_id
  · intro a b _ ha hb
    simp [blank, not_not.mp ha, not_not.mp hb]

variable [MeasurableMul₂ G] [MeasurableInv G]
  [StandardBorelSpace M] [Nonempty M]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MulAction G Y] [MeasurableSMul₂ G Y] {v : (ℕ → A) → Y}

/-- The geometric estimates are used only under a strict deficit.
At equality the tail is still recovered without invoking an annular test. -/
theorem dimension_and_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Late p L m v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : PairCost.excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (strict : s < cap → (∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, a ∈ t) ∧
      FiniteMaskBound p L m s) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  have hle : ENNReal.ofReal s ≤ rate p L m := hi ▸ rate_ge hm hv
  have heq : ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) := by
    refine le_antisymm (le_min hle (ENNReal.ofReal_le_ofReal hc)) ?_
    rcases hc.eq_or_lt with h | h
    · exact min_le_of_right_le (ENNReal.ofReal_le_ofReal (le_of_eq h.symm))
    · obtain ⟨ht, hf⟩ := strict h
      exact min_le_of_left_le (masked_upper hL hm hs (walk_of_finite_masks ht hf))
  refine ⟨heq, ?_⟩
  intro hr E
  rw [min_eq_left hr] at heq
  have hzero := no_deficit hm hv (hi.trans_ne ENNReal.ofReal_ne_top)
    (hi.trans heq).ge
  exact all_events hL hm hv (action_record hL hm hv.1 he) hzero E

end ExactA.Strict
