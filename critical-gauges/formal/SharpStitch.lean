import SharpPack

/-!
## Recovery of the original law

The concatenation factor produces an iid sequence of letters, and the
first-return process along this factor reads the prescribed independent
excursions on the same sample space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape
open Address

variable {I G : Type*} [Group G] {q : I → G}

theorem feed_stream {u : ℕ → I} (pos : ∀ i : ℕ, 0 < firstReturn q ((advance q)^[i] u))
    {k i : ℕ} (hi : i ≤ k) : feed k (stream (advance q) (pack q) u) i = u i := by
  induction k generalizing i u with
  | zero =>
    have h : 0 < firstReturn q u := pos 0
    rw [feed]
    change (if i < firstReturn q u then u i else u 0) = _
    rw [if_pos (by omega)]
  | succ k ih =>
    have h : 0 < firstReturn q u := pos 0
    rw [feed]
    rw [show (stream (advance q) (pack q) u 0).1 = firstReturn q u from rfl]
    by_cases hi' : i < firstReturn q u
    · rw [if_pos hi']
      change (if i < firstReturn q u then u i else u 0) = _
      rw [if_pos hi']
    · rw [if_neg hi']
      change feed k (stream (advance q) (pack q) (advance q u)) (i-firstReturn q u) = _
      rw [ih (fun j => pos (j+1)) (by omega)]
      exact congrArg u (Nat.sub_add_cancel (le_of_not_gt hi'))

def join (q : I → G) (x : ℕ → ℕ → I) := stitch (fun i => pack q (x i))

variable [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {x : ℕ → ℕ → I}

omit [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] in
theorem join_initial (q : I → G) (x : ℕ → ℕ → I) {i : ℕ} (hi : i < firstReturn q (x 0)) :
    x 0 i = join q x i := by
  rw [join,initial _ hi]
  exact (if_pos hi).symm

theorem join_advance (hq : Continuous q) (pos : ∀ i : ℕ, 0 < firstReturn q (x i)) :
    advance q (join q x) = join q (fun j => x (j+1)) := by
  have eq := first_fixed hq (pos 0) (fun i hi => join_initial q x hi)
  rw [advance,← eq]
  exact skip (s := fun i => pack q (x i)) pos

theorem join_iter (hq : Continuous q) (pos : ∀ i : ℕ, 0 < firstReturn q (x i)) (n : ℕ) :
    (advance q)^[n] (join q x) = join q (fun j => x (j+n)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,join_advance hq pos,ih (fun i => pos (i+1))]
    simp [Nat.add_assoc]

variable [Finite G] (p : Measure I) [IsProbabilityMeasure p]

theorem stitch_law (hq : Continuous q) [IsProbabilityMeasure ((iid p).map (pack q))] :
    MeasurePreserving stitch (iid ((iid p).map (pack q))) (iid p) := by
  have m := (read_pack hq).law hq p
  refine ⟨stitch_measurable,?_⟩
  rw [← m.map_eq,Measure.map_map stitch_measurable m.measurable]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  have pos : ∀ᵐ u ∂iid p, ∀ i : ℕ, 0 < firstReturn q ((advance q)^[i] u) :=
    ae_all_iff.mpr fun i => ((advance_law hq p).iterate i).quasiMeasurePreserving.ae
      (returns_ae hq p)
  filter_upwards [pos] with u hu
  exact funext fun i => feed_stream hu (le_refl i)

theorem join_law (hq : Continuous q) :
    MeasurePreserving (join q) (iid (iid p)) (iid p) := by
  haveI : IsProbabilityMeasure ((iid p).map (pack q)) := Measure.isProbabilityMeasure_map (read_pack hq).measurable.aemeasurable
  exact (stitch_law p hq).comp (observe (iid p) (J := ℕ) (read_pack hq).measurable)

theorem read_same (hq : Continuous q) {u v : ℕ → I} (pos : 0 < firstReturn q u)
    (eq : ∀ i < firstReturn q u, u i = v i) : readLoop p hq u = readLoop p hq v := by
  have r := first_fixed hq pos eq
  have s := read_fixed eq
  unfold readLoop
  rw [← r, s]

theorem join_read (hq : Continuous q) (pos : ∀ i : ℕ, 0 < firstReturn q (x i)) (n : ℕ) :
    stream (advance q) (readLoop p hq) (join q x) n = readLoop p hq (x n) := by
  rw [stream,join_iter hq pos]
  symm
  refine read_same p hq (pos n) ?_
  intro i hi
  have h := join_initial q (fun j => x (j+n)) (i := i) (by simpa using hi)
  simpa only [zero_add] using h

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
