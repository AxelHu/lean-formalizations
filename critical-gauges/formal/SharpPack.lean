import SharpTape
import SharpLoops

/-!
## Joining independent excursions

An excursion is stored as its length and a padded sequence. The padding
never enters the concatenation and reveals no part of the next excursion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape
open Address

abbrev Pack (I : Type*) := ℕ × (ℕ → I)

variable {I G : Type*}

def tail (s : ℕ → Pack I) (i : ℕ) := s (i+1)

def feed : ℕ → (ℕ → Pack I) → ℕ → I
  | 0,s,i => (s 0).2 i
  | k+1,s,i => if i < (s 0).1 then (s 0).2 i else feed k (tail s) (i - (s 0).1)

def stitch (s : ℕ → Pack I) (i : ℕ) := feed i s i

theorem enough {s : ℕ → Pack I} (pos : ∀ i, 0 < (s i).1) {i k l : ℕ}
    (ki : i ≤ k) (li : i ≤ l) : feed k s i = feed l s i := by
  induction k generalizing i l s with
  | zero =>
    have h := pos 0
    cases l with
    | zero => rfl
    | succ l => rw [feed,feed,if_pos (by omega)]
  | succ k ih =>
    have h := pos 0
    cases l with
    | zero => rw [feed,feed,if_pos (by omega)]
    | succ l =>
      rw [feed,feed]
      split
      · rfl
      · exact ih (fun j => pos (j+1)) (by omega) (by omega)

theorem initial (s : ℕ → Pack I) {i : ℕ} (hi : i < (s 0).1) : stitch s i = (s 0).2 i := by
  unfold stitch
  cases i with
  | zero => rfl
  | succ n => rw [feed,if_pos hi]

theorem skip {s : ℕ → Pack I} (pos : ∀ i, 0 < (s i).1) :
    rest (s 0).1 (stitch s) = stitch (tail s) := by
  funext i
  have h := pos 0
  change feed (i+(s 0).1) s (i+(s 0).1) = _
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (show i + (s 0).1 ≠ 0 by omega)
  rw [e,feed,if_neg (by omega),show n+1 - (s 0).1 = i by omega]
  exact enough (fun j => pos (j+1)) (by omega) le_rfl

variable [MeasurableSpace I]

theorem tail_measurable : Measurable (tail (I := I)) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)

theorem feed_measurable (k i : ℕ) : Measurable (fun s : ℕ → Pack I => feed k s i) := by
  induction k generalizing i with
  | zero => exact (measurable_pi_apply i).comp (measurable_pi_apply 0).snd
  | succ k ih =>
    simp only [feed]
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0).fst)
    · exact (measurable_pi_apply i).comp (measurable_pi_apply 0).snd
    · let f : (ℕ → Pack I) × ℕ → I := fun x => feed k x.1 x.2
      have mf : Measurable f := measurable_from_prod_countable_left ih
      exact mf.comp (tail_measurable.prodMk (measurable_const.sub (measurable_pi_apply 0).fst))

theorem stitch_measurable : Measurable (stitch (I := I)) :=
  measurable_pi_lambda _ fun i => feed_measurable i i

variable [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I] {q : I → G}

def pack (q : I → G) (u : ℕ → I) : Pack I :=
  (firstReturn q u, fun i => if i < firstReturn q u then u i else u 0)

theorem first_fixed (hq : Continuous q) {u v : ℕ → I} (pos : 0 < firstReturn q u)
    (eq : ∀ i < firstReturn q u, u i = v i) : firstReturn q u = firstReturn q v := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [e] at eq ⊢
  exact ((return_past hq n).fixed u v eq).mp e |>.symm

theorem read_pack (hq : Continuous q) : Reading q (pack q) := by
  constructor
  · exact (measurable_return hq).prodMk (measurable_pi_lambda _ fun i =>
      Measurable.ite (measurableSet_lt measurable_const (measurable_return hq))
        (measurable_pi_apply i) (measurable_pi_apply 0))
  · intro u v pos eq
    unfold pack
    rw [← first_fixed hq pos eq]
    congr 1
    funext i
    split
    · exact eq i ‹_›
    · exact eq 0 pos

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
