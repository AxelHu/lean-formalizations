import FieldTrials.Conversion
import FieldTrials.Exchange

/-! # Additional observations on a standard Borel space -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FieldTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials
open FlagWindows

section Clocks

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {V : Type*} [MeasurableSpace V] {W : ℕ → Type*} [∀ l, MeasurableSpace (W l)]
    {l t : ℕ}

/-- The time l of conditioning can be later than the mesh time t. -/
structure Clock (d : ℕ) where
  i : ℕ
  l : ℕ
  t : ℕ
  early : i ≤ l
  first : Block d
  coarse : Block d

def timeAt (w : ℕ → Block d) (h : i ≤ l) (t : ℕ) : Clock d where
  i := i
  l := l
  t := t
  early := h
  first := power (bits (w i))
  coarse := power (bits (w t))

def alarm (r : TestTriple d n) : Clock d where
  i := min r.1.1.1.val r.1.2.1.val
  l := r.1.2.1.val
  t := r.2.1.val
  early := min_le_right _ _
  first := power (code r.1.1)
  coarse := power (code r.2)

lemma ring_at {w : ℕ → Block d} (hz : ∀ j ≤ n^2, short (n^2) (bits (w j)))
    (hi : i ≤ l) (hl : l ≤ n^2) (ht : t ≤ n^2) :
    ∃ j, alarm (lookup d n j) = timeAt w hi t := by
  let u : TestTriple d n := ((index (hi.trans hl) (hz i (hi.trans hl)),
    index hl (hz l hl)),index ht (hz t ht))
  refine ⟨(lookup d n).symm u,?_⟩
  rw [Equiv.apply_symm_apply]
  dsimp only [alarm,u,timeAt,FlagWindows.index,code]
  simp only [min_eq_left hi]
  rfl

/-- Both maps are fixed on the full source before probabilities are
evaluated. The auxiliary observation need not have countable range. -/
structure Menu (d : ℕ) (Ω V : Type*) (W : ℕ → Type*)
    [MeasurableSpace Ω] [MeasurableSpace V] [∀ l, MeasurableSpace (W l)] where
  side : ℕ → (r : Clock d) → Ω → W r.l
  test : ℕ → Clock d → Ω → V
  side_m : ∀ n r, Measurable (side n r)
  test_m : ∀ n r, Measurable (test n r)

/-- The observation has to know the chart prefix, not the mesh time. -/
def Refines (M : Menu d Ω V W) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) :=
  ∀ n r, ∃ f : W r.l → History Y A r.i, ∀ x, f (M.side n r x) = past v a T r.i x

omit [MeasurableSpace Ω] [MeasurableSpace Y] in
lemma extend {Q R H : Type*} {f : Ω → Q} {g : Ω → R}
    (h : MeshCounts.On E v f g C) {z : Ω → H} (p : H → Y) (hp : ∀ x, p (z x) = v x) :
    MeshCounts.On E z f g C := by
  intro y b
  obtain ⟨s,hs,he⟩ := h (p y) b
  refine ⟨s,hs,fun x hx hi ↦ he x ⟨?_,hx.2⟩ hi⟩
  exact (hp x).symm.trans (congrArg p hx.1)

end Clocks

section SwitchAt

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {V : Type*} [MeasurableSpace V] {W : ℕ → Type*} [∀ l, MeasurableSpace (W l)]
    {l t : ℕ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [∀ l, StandardBorelSpace (W l)] [Countable V] [MeasurableSingletonClass V]

def sharedAt (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Charts d Ω Y A J)
    (X : Ω → Frame d) (M : Menu d Ω V W) (n : ℕ) (r : Clock d) (x : Ω) (c : ℝ) :=
  Exchangeable (post μ (M.side n r) x)
    (report X r.coarse)
    (LocalTiles.address (U.number r.i) (U.frame r.i) (relative_width r.coarse r.first))
    (M.test n r) x c

lemma on_clock (B : Record μ v T a) (hX : BorelFrame X) (he : MeasurableSet E)
    (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (M : Menu d Ω V W) (hm : Refines M v a T) (n : ℕ) (r : Clock d) (H c : ℝ) :
    μ {x | ¬(Shrinks (relative_width r.coarse r.first) →
      x ∈ preciseAt X P v a T E C H r.first r.i →
      sharedAt μ U X M n r x (toll d (Fintype.card J) H+c))} ≤ 4*mass (-c) := by
  by_cases hs : Shrinks (relative_width r.coarse r.first)
  · simp only [hs,true_implies]
    obtain ⟨ha,hb⟩ := two_lists hc h r.i r.coarse r.first H hs
    obtain ⟨p,hp⟩ := hm n r
    exact interchange μ (M.side_m n r)
      (precise_m B hX P he _ _ _ _) (report_m hX _)
      (pair_m (U.number_m _) (report_m (U.frame_m _) (relative_width r.coarse r.first)))
      (M.test_m n r) (extend ha p hp) (extend hb p hp) c
  simp [hs]

end SwitchAt

end FieldTrials
end
