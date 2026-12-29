import SharpRegularity
import SharpDynamics

/-!
## One stationary diagonal factor

Here P is the proximal representation, D the original diagonal factor.
Only a single-letter martingale correction and a bounded comparison of
log norms on support words are used. The all-interval error is proved.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω I V : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
  [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
  {w : Ω → ℕ → I} {P : I → V →L[ℝ] V}
  {x : ℕ → Ω → V} {f : ℕ → Ω → V →L[ℝ] ℝ} {H : ℕ → MeasurableSpace Ω}

/-- Stationary forward and dual line data for a proximal action. The scalar
multipliers are signed, allowing arbitrary unit choices on projective space. -/
structure Stationary (μ : Measure Ω) (H : ℕ → MeasurableSpace Ω)
    (w : Ω → ℕ → I) (P : I → V →L[ℝ] V) (x : ℕ → Ω → V)
    (f : ℕ → Ω → V →L[ℝ] ℝ) : Prop where
  le : ∀ i, H i ≤ m
  mono : Monotone H
  step : ∀ i, Measurable[H (i+1)] (fun ω => P (w ω i))
  line : ∀ i, Measurable[H i] (x i)
  dual : ∀ i, Measurable (f i)
  future : ∀ i, Indep (H i) (MeasurableSpace.comap (f i) inferInstance) μ
  dual_law : ∀ i, μ.map (f i) = μ.map (f 0)
  line_law : ∀ i, μ.map (x i) = μ.map (x 0)
  unit : ∀ᵐ ω ∂μ, ∀ i, ‖f i ω‖ = 1
  norm : ∀ᵐ ω ∂μ, ∀ i, ‖x i ω‖ = 1
  forward : ∀ᵐ ω ∂μ, ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P (w ω i) (x i ω) = c • x (i+1) ω
  backward : ∀ᵐ ω ∂μ, ∀ i, ∃ c : ℝ, c ≠ 0 ∧ (f (i+1) ω).comp (P (w ω i)) = c • f i ω

/-- Product of the proximal action on an arbitrary interval of the sample. -/
def segment (w : Ω → ℕ → I) (P : I → V →L[ℝ] V) (i m : ℕ) (ω : Ω) :=
  block (P ∘ w ω) i m

omit [BorelSpace V] [BorelSpace (V →L[ℝ] ℝ)] in
theorem Stationary.lines (h : Stationary μ H w P x f) :
    Lines μ H (segment w P) x f where
  le := h.le
  mono := h.mono
  line := h.line
  dual := h.dual
  future := h.future
  dual_law := h.dual_law
  line_law := h.line_law
  matrix i j := by
    induction j with
    | zero => exact measurable_const (a := (1 : V →L[ℝ] V))
    | succ j ih =>
      have prev := ih.mono (h.mono (Nat.le_succ (i+j))) le_rfl
      have last := h.step (i+j)
      change Measurable[H (i+(j+1))] (fun ω => block (P ∘ w ω) i (j+1))
      simp only [block_succ, Function.comp_apply]
      letI := H (i+j+1)
      exact last.mul prev
  unit i := h.unit.mono fun _ un => (un i).le
  nonzero i j := by
    filter_upwards [h.forward,h.norm] with ω act norm
    exact block_nonzero (P := P ∘ w ω) (x := fun k => x k ω) act norm i j
  transport i j := by
    filter_upwards [h.backward,h.unit] with ω act norm
    exact backward_pair (P := P ∘ w ω) (f := fun k => f k ω) act norm i j _

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : I → D →L[ℝ] D} {S : Ω → ℕ → E} {z : E} {r a C K M : ℝ}
  {ψ : Ω → ℕ → ℝ} [IsProbabilityMeasure μ]

/-- From the external proximal representation, centering and hyperplane
regularity inputs to the diagonal case of the sharp return theorem. -/
theorem Stationary.family (h : Stationary μ H w P x f)
    (avoid : ∀ v : V, v ≠ 0 → ∀ᵐ g ∂μ.map (f 0), g v ≠ 0)
    (reg : ∀ᵐ g ∂μ.map (f 0),
      (∫⁻ v, ENNReal.ofReal ((Real.log |g v|)^2) ∂μ.map (x 0)) ≤ ENNReal.ofReal M)
    (inj : ∀ i, Function.Injective (T i))
    (pr : 0 < r) (compare : ∀ u, |logOp P u - r * logOp T u| ≤ C)
    (one : ∀ᵐ ω ∂μ, Centered (P ∘ w ω) (fun i => x i ω) (ψ ω) r a (S ω) z)
    (init : ∀ᵐ ω ∂μ, S ω 0 = 0) (bounded : ∀ᵐ ω ∂μ, ∀ i, |ψ ω i| ≤ K) :
    Family μ S w T {(a,z)} := by
  have rep (ω : Ω) (i j : ℕ) :
      |cost (P ∘ w ω) i j - r * cost (T ∘ w ω) i j| ≤ C := by
    simp only [cost, prod_map]
    exact compare _
  have xm := (h.line 0).mono (h.le 0) le_rfl
  have unit : ∀ᵐ v ∂μ.map (x 0), ‖v‖ = 1 := by
    rw [ae_map_iff xm.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    exact h.norm.mono fun _ u => u 0
  have lines := h.lines
  have regular := lines.uniform avoid (lines.initial_pos unit avoid) (lines.log_pair reg)
  constructor
  · filter_upwards [regular,h.forward,h.norm,one,init,bounded] with ω uniform act norm step zero b
    exact (block_diagonal (T := T ∘ w ω) (P := P ∘ w ω) (x := fun i => x i ω)
      (fun i => inj _) pr act norm step zero b (rep ω) uniform).bounds
  · rintro p hp
    rw [Set.mem_singleton_iff.mp hp]
    refine ⟨(C+2*K)/r, ?_⟩
    filter_upwards [h.forward,h.norm,one,init,bounded] with ω act norm step zero b
    exact endpoint_bound (T := T ∘ w ω) (P := P ∘ w ω) (x := fun i => x i ω)
      pr act norm step zero b (rep ω)

end FlagRecovery.Barrier.Passage.Sharp
end
