import SharpGate
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
## The all-interval estimate for projective products

A forward filtration suffices. At a fixed terminal time the backwards
projective covector is independent of this filtration. This remains useful
even though the initial pairing is not independent of the first crossing.
-/

noncomputable section
open Filter Topology ProbabilityTheory MeasureTheory
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω V : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
  [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Enlarge the history by one bit indicating the crossing. -/
theorem probe_gate {A₀ : ℕ → MeasurableSpace Ω} {k : ℕ} {B : Ω → V →L[ℝ] V}
    {F : Ω → V →L[ℝ] ℝ} {A U : Set Ω} {δ : ℝ}
    (le : A₀ k ≤ m) (am : MeasurableSet[A₀ k] A) (bm : Measurable[A₀ k] B)
    (fm : Measurable F) (ind : Indep (A₀ k) (MeasurableSpace.comap F inferInstance) μ)
    (pd : 0 < δ) (tr : transverse (μ.map F) δ)
    (inc : ∀ᵐ ω ∂μ, ω ∈ A → (δ / 2) * ‖B ω‖ ≤ ‖(F ω).comp (B ω)‖ → ω ∈ U) :
    μ A ≤ 2 * μ (A ∩ U) := by
  let X := fun ω => (A.indicator (fun _ => (1:ℝ)) ω, B ω)
  let E := {x : ℝ × (V →L[ℝ] V) | x.1 = 1}
  let G := {x : (ℝ × (V →L[ℝ] V)) × (V →L[ℝ] ℝ) |
    (δ/2) * ‖x.1.2‖ ≤ ‖x.2.comp x.1.2‖}
  have pastX : Measurable[A₀ k] X := by
    letI := A₀ k
    exact (measurable_const.indicator am).prodMk bm
  have xm : Measurable X := pastX.mono le le_rfl
  have dep : IndepFun X F μ := indep_of_indep_of_le_left ind
    (measurable_iff_comap_le.mp pastX)
  have em : MeasurableSet E := measurable_fst (measurableSet_singleton _)
  have gm : MeasurableSet G := by
    refine (isClosed_le ?_ ?_).measurableSet
    · exact continuous_const.mul (continuous_fst.snd.norm)
    · exact (continuous_snd.clm_comp continuous_fst.snd).norm
  have eq : X ⁻¹' E = A := by
    ext ω
    by_cases ha : ω ∈ A <;> simp [E,X,ha]
  rw [← eq]
  apply gate (X := X) (F := F) (A := E) (G := G) xm fm dep em gm (fun x _ => matrix_probe pd tr x.2)
  filter_upwards [inc] with ω h hw ok
  exact h (show ω ∈ A by rw [← eq]; exact hw) ok

variable {B : ℕ → ℕ → Ω → V →L[ℝ] V} {x : ℕ → Ω → V}
    {f : ℕ → Ω → V →L[ℝ] ℝ}

/-- Loss relative to the forward stationary line on the interval [i,i+j). -/
def loss (B : ℕ → ℕ → Ω → V →L[ℝ] V) (x : ℕ → Ω → V)
    (i j : ℕ) (ω : Ω) :=
  Real.log ‖B i j ω‖ - Real.log ‖B i j ω (x i ω)‖

def pair (x : ℕ → Ω → V) (f : ℕ → Ω → V →L[ℝ] ℝ) (i : ℕ) (ω : Ω) :=
  |f i ω (x i ω)|

def threshold (x : ℕ → Ω → V) (f : ℕ → Ω → V →L[ℝ] ℝ)
    (δ : ℝ) (i : ℕ) (ω : Ω) :=
  -Real.log (pair x f i ω) - Real.log (δ / 2)

/-- Basic independence, stationarity and projective identities. -/
structure Lines (μ : Measure Ω) (H : ℕ → MeasurableSpace Ω)
    (B : ℕ → ℕ → Ω → V →L[ℝ] V) (x : ℕ → Ω → V) (f : ℕ → Ω → V →L[ℝ] ℝ) : Prop where
  le : ∀ i, H i ≤ m
  mono : Monotone H
  matrix : ∀ i j, Measurable[H (i+j)] (B i j)
  line : ∀ i, Measurable[H i] (x i)
  dual : ∀ i, Measurable (f i)
  future : ∀ i, Indep (H i) (MeasurableSpace.comap (f i) inferInstance) μ
  dual_law : ∀ i, μ.map (f i) = μ.map (f 0)
  line_law : ∀ i, μ.map (x i) = μ.map (x 0)
  unit : ∀ i, ∀ᵐ ω ∂μ, ‖f i ω‖ ≤ 1
  nonzero : ∀ i j, ∀ᵐ ω ∂μ, 0 < ‖B i j ω (x i ω)‖
  transport : ∀ i j, ∀ᵐ ω ∂μ,
    pair x f i ω * ‖(f (i+j) ω).comp (B i j ω)‖ = |f (i+j) ω (B i j ω (x i ω))|

variable {H : ℕ → MeasurableSpace Ω}

omit [IsProbabilityMeasure μ] [BorelSpace (V →L[ℝ] ℝ)] in
theorem Lines.measurable_first (h : Lines μ H B x f) (i : ℕ) (t : ℝ) (j : ℕ) :
    MeasurableSet[H (i+j)] (first (loss B x i) t j) := by
  have ml (k : ℕ) (hk : k ≤ j) : Measurable[H (i+j)] (loss B x i k) := by
    have mat := (h.matrix i k).mono (h.mono (Nat.add_le_add_left hk i)) le_rfl
    have vec := (h.line i).mono (h.mono (Nat.le_add_right i j)) le_rfl
    letI := H (i+j)
    have app : Measurable[H (i+j)] (fun ω => B i k ω (x i ω)) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp (mat.prodMk vec)
    exact mat.norm.log.sub app.norm.log
  unfold first
  simp only [Set.setOf_and, Set.setOf_forall]
  exact (measurableSet_lt measurable_const (ml j le_rfl)).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
      measurableSet_le (ml k (Nat.le_of_lt hk)) measurable_const)

theorem Lines.dual_tail (h : Lines μ H B x f) {δ : ℝ} (pd : 0 < δ)
    (tr : transverse (μ.map (f 0)) δ)
    (nz : ∀ i, ∀ᵐ ω ∂μ, 0 < pair x f i ω) (i : ℕ) (t : ℝ) :
    μ {ω | ∃ j, t < loss B x i j ω} ≤ 2 * μ {ω | t < threshold x f δ i ω} := by
  have xm := (h.line i).mono (h.le i) le_rfl
  have pm : Measurable (pair x f i) :=
    ((continuous_fst.clm_apply continuous_snd).measurable.comp
      ((h.dual i).prodMk xm)).norm
  have um : Measurable (threshold x f δ i) := pm.log.neg.sub measurable_const
  apply Sharp.dual_tail (fun j => (h.le _ _ (h.measurable_first i t j)))
    (measurableSet_lt measurable_const um)
  intro j
  apply probe_gate (A₀ := H) (k := i+j) (h.le _) (h.measurable_first i t j) (h.matrix i j)
    (h.dual _) (h.future _) pd (by rwa [h.dual_law])
  filter_upwards [nz i, h.nonzero i j, h.unit (i+j), h.transport i j] with ω p bx u trn hit ok
  exact small_pair p (half_pos pd) bx u trn hit.1 ok

end FlagRecovery.Barrier.Passage.Sharp
end
