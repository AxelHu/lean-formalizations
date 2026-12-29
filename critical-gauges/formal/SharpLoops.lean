import SharpSpeed

/-!
## Canonical return words and automatic clock construction

The return alphabet comprises all nonempty support words in the kernel
of the finite quotient. A partial product has the exact value of the
corresponding excursion. No measure structure on a list of letters is
required by the flag argument.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G J Ω : Type*} [Group G]
  [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p] {q : I → G}
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]

/-- It is convenient to include concatenations of excursions as letters.
The realized letters are the individual first-return words. -/
def Loop (p : Measure I) (q : I → G) :=
  {u : List I // u ≠ [] ∧ (∀ i ∈ u, i ∈ p.support) ∧ state q u = 1}

theorem loop_ae (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    ∀ᵐ u ∂iid p, ∃ y : Loop p q, y.val = readWord u (firstReturn q u) := by
  filter_upwards [typical_support (MeasurePreserving.id (iid p)),returns_ae hq p]
    with u supp pos
  have ne : readWord u (firstReturn q u) ≠ [] :=
    List.length_pos_iff.mp (by rwa [read_length])
  exact ⟨⟨_,ne,supp _,(first_hit pos).2⟩,rfl⟩

open Classical in
def readLoop (p : Measure I) [IsProbabilityMeasure p] (hq : Continuous q) (u : ℕ → I) :
    Loop p q :=
  if h : ∃ y : Loop p q, y.val = readWord u (firstReturn q u) then h.choose
  else (loop_ae hq p).exists.choose_spec.choose

theorem readLoop_ae (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    ∀ᵐ u ∂iid p, ∀ i : ℕ,
      (stream (advance q) (readLoop p hq) u i).val =
        readWord ((advance q)^[i] u) (firstReturn q ((advance q)^[i] u)) := by
  have base : ∀ᵐ u ∂iid p, (readLoop p hq u).val = readWord u (firstReturn q u) := by
    filter_upwards [loop_ae hq p] with u hu
    rw [readLoop,dif_pos hu]
    exact hu.choose_spec
  exact ae_all_iff.mpr fun i => ((advance_law hq p).iterate i).quasiMeasurePreserving.ae base

variable {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {m : I → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℕ → I}

def grouped (p : Measure I) (q : I → G)
    (T : ∀ j, I → V j →L[ℝ] V j) (j : J) (u : Loop p q) := prodOp (T j) u.val

/-- A square-integrable envelope for the log of both operator norms.
It may be the maximum over the finitely many coordinates. -/
structure Second (p : Measure I) (T : ∀ j, I → V j →L[ℝ] V j) (m : I → ℝ) : Prop where
  measurable : Measurable m
  square : Integrable (fun i => m i ^ 2) p
  nonneg : ∀ i, 0 ≤ m i
  inj : ∀ j i, Function.Injective (T j i)
  up : ∀ j i, height (T j i) ≤ m i
  inv : ∀ j i, ∃ U : V j →L[ℝ] V j, Function.Injective U ∧ U * T j i = 1 ∧ height U ≤ m i

def readings (p : Measure I) [IsProbabilityMeasure p] (hq : Continuous q)
    (w : Ω → ℕ → I) (x : Ω) :=
  stream (advance q) (readLoop p hq) (w x)

theorem Second.clock (s : Second p T m) (law : MeasurePreserving w μ (iid p))
    (hq : Continuous q) :
    Excursion μ q w (readings p hq w) T (grouped p q T)
      (fun x => times q (w x)) (fun x => m ∘ w x) (meanTime p q) where
  pos := mean_pos hq p
  start := Eventually.of_forall fun _ => times_zero _ _
  increasing := law.quasiMeasurePreserving.ae (times_increasing hq p)
  complete := Eventually.of_forall fun _ => Sharp.complete _ _
  speed := law.quasiMeasurePreserving.ae (times_speed hq p)
  letters := by
    filter_upwards [law.quasiMeasurePreserving.ae (readLoop_ae hq p)] with x hx
    intro j
    exact read_returns fun n => congrArg (prodOp (T j)) (hx n)
  nonneg := Eventually.of_forall fun _ _ => s.nonneg _
  control := Eventually.of_forall fun _ j =>
    ⟨fun _ => s.inj j _, fun _ => s.nonneg _, fun _ => s.up j _, fun _ => s.inv j _⟩
  law := budget_law law hq s.measurable
  moment := by
    simp_rw [budget_eq]
    exact law.integrable_comp_of_integrable (return_square hq p s.measurable s.square)

end FlagRecovery.Barrier.Passage.Sharp
end
