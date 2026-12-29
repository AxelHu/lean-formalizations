import SpectralChoice
import SpectralSVD

/-! A Borel choice of both orthogonal factors, valid on the entire
injective locus and allowing repeated singular values. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral
open Module Matrix WithLp
variable {d : ℕ}

abbrev Parameter (d : ℕ) := Op d × (Fin d → ℝ)

def Graph (d : ℕ) : Set (Parameter d × (Frame d × Frame d)) :=
  {t | coordinates d t.1.1 = t.2.1.U * Matrix.diagonal (Real.exp ∘ t.1.2) * t.2.2.U}

theorem graph_closed (d : ℕ) : IsClosed (Graph d) := by
  have h : Continuous (fun t : Parameter d × (Frame d × Frame d) => Real.exp ∘ t.1.2) :=
    continuous_pi fun i => Real.continuous_exp.comp
      ((continuous_apply i).comp continuous_fst.snd)
  have g : Continuous (coordinates d) := (coordinates d).toLinearMap.continuous_of_finiteDimensional
  exact isClosed_eq (g.comp continuous_fst.fst)
    (((Frame.continuous_U.comp continuous_snd.fst).mul h.matrix_diagonal).mul
      (Frame.continuous_U.comp continuous_snd.snd))

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSpace (Op d)] [BorelSpace (Op d)]

theorem measurable_logs {B : Y → Op d} (m : Measurable B)
    (inj : ∀ y, Function.Injective (B y)) : Measurable (fun y => logs d (B y)) := by
  have e : (fun y => logs d (B y)) = (fun y => -affineSides (d := d) (B y)) := by
    ext y i
    simp [logs,affineSides]
  rw [e]
  exact (measurable_axes m inj (euclidean_rank d)).neg

theorem measurable_svd {B : Y → Op d} (m : Measurable B)
    (inj : ∀ y, Function.Injective (B y)) :
    ∃ L R : Y → Frame d, Measurable L ∧ Measurable R ∧
      ∀ y, coordinates d (B y) =
        (L y).U * Matrix.diagonal (Real.exp ∘ logs d (B y)) * (R y).U := by
  have f (y : Y) : ∃ v, ((B y,logs d (B y)),v) ∈ Graph d := by
    obtain ⟨l,r,e⟩ := factorization (B y) (inj y)
    exact ⟨(l,r),e⟩
  obtain ⟨s,ms,e⟩ := Choice.select (graph_closed d) (m.prodMk (measurable_logs m inj)) f
  exact ⟨fun y => (s y).1,fun y => (s y).2,ms.fst,ms.snd,e⟩

end Critical.Selected.Spectral
end
