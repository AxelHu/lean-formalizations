import SpectralEquivariance

/-! Turn the Euclidean matrix walk and its limiting partial flag
into the geometry used for the conditional carrier theorem. The
inputs make no reference to a selected SVD or any price model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral
open Module Matrix WithLp
variable {d : ℕ}

open Cuts
variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {B : M × A → Op d} {K : Cuts d}
    {X : (ℕ → M × A) → Mat d}


local instance : MeasurableSpace (Mat d) := borel _
local instance : BorelSpace (Mat d) := ⟨rfl⟩

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {obs : (K.levels → Submodule ℝ (Fin d → ℝ)) → E}

structure FlagInputs (p : Measure (M × A)) [IsProbabilityMeasure p] (B : M × A → Op d)
    (K : Cuts d) (X : (ℕ → M × A) → Mat d)
    (obs : (K.levels → Submodule ℝ (Fin d → ℝ)) → E) : Prop where
  measurable : Measurable X
  observed : Measurable (fun t => obs (K.flag (X t)))
  transverse : ∀ U : Mat d, Uᵀ * U = 1 →
    ∀ᵐ t ∂Critical.Selected.stream p, K.good (U * X t)
  equivariant : Equivariant p B K X
  smooth : LocallyLipschitz
    (fun z : Frame d × (K.roots → ℝ) => K.readChart obs z.1.U z.2)

variable [MeasurableSpace (Op d)] [BorelSpace (Op d)] [MeasurableMul₂ (Op d)]

theorem FlagInputs.setup (i : FlagInputs p B K X obs) (m : Measurable B)
    (inj : ∀ t, Function.Injective (B t)) :
    ∃ S : FlagSetup p K (Frame d) E, S.X = X ∧ S.obs = obs ∧
      (fun n y => S.a n (pastOf n pack y)) = spectrum B d := by
  have ms := slopes_measurable B m
  have si := slopes_inj B inj
  choose L R _ml mr eq using fun n => measurable_svd (ms n) (si n)
  have good := i.equivariant.all

  refine ⟨{
    U := Frame.U
    continuous := Frame.continuous_U
    obs := obs
    lip := i.smooth
    X := X
    mx := i.measurable
    mo := i.observed
    transverse := fun v => i.transverse v.U v.orthogonal
    left := L
    right := R
    mr := mr
    a := fun n w => logs d (slopes B n w)
    ma := fun n => measurable_logs (ms n) (si n)
    anti := fun n w => ordered_logs _ (si n w)
    equivariant := ?_ },rfl,rfl,rfl⟩
  filter_upwards [good] with t ht
  intro n
  dsimp only
  specialize ht n
  unfold prefixMap at ht
  rw [eq n,Matrix.mul_assoc _ (R n _).U] at ht
  exact ht

end Critical.Selected.Spectral
end
