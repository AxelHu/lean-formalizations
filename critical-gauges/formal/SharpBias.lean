import SharpPair
import SharpPrepared

/-!
## Centering a projective cocycle

The centering datum is the single-matrix identity at every fixed unit
vector. There is no conditioning, random time, or martingale in this
input. Moments of the random cocycle follow from the two logarithmic
bounds and boundedness of the transfer.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {D X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem TwoSided.unit_bound {A : X →L[ℝ] X} {b : ℝ} (h : TwoSided A b)
    {v : X} (one : ‖v‖ = 1) : |Real.log ‖A v‖| ≤ b := by
  have pos : 0 < ‖A v‖ := by
    rw [norm_pos_iff]
    intro e
    have z := h.inj (e.trans (map_zero A).symm)
    simp [z] at one
  apply abs_le.mpr
  constructor
  · obtain ⟨B,_,eq,hi⟩ := h.back
    have le := B.le_opNorm (A v)
    change ‖(B * A) v‖ ≤ _ at le
    rw [eq,ContinuousLinearMap.one_apply,one] at le
    have pb : 0 < ‖B‖ := pos_of_mul_pos_left (zero_lt_one.trans_le le) pos.le
    have a := Real.log_le_log zero_lt_one le
    rw [Real.log_one,Real.log_mul pb.ne' pos.ne'] at a
    unfold height at hi
    linarith
  · have le := A.le_opNorm v
    rw [one,mul_one] at le
    exact (Real.log_le_log pos le).trans h.up

variable [MeasurableSpace D] {ν : Measure D}

def MatrixMoment (ν : Measure D) (A : D → X →L[ℝ] X) :=
  ∃ b : D → ℝ, MemLp b 2 ν ∧ ∀ᵐ u ∂ν, TwoSided (A u) (b u)

theorem MatrixMoment.transpose [FiniteDimensional ℝ X] {A : D → X →L[ℝ] X}
    (h : MatrixMoment ν A) : MatrixMoment ν (Sharp.transpose ∘ A) := by
  obtain ⟨b,hb,ae⟩ := h
  refine ⟨b,hb,?_⟩
  filter_upwards [ae] with u hu
  obtain ⟨B,inj,eq,up⟩ := hu.back
  refine ⟨transpose_inj hu.inj,by simpa [height,transpose_norm] using hu.up,
    Sharp.transpose B,transpose_inj inj,?_,by simpa [height,transpose_norm] using up⟩
  ext f v
  change f (A u (B v)) = f v
  refine congrArg f (inj ?_)
  change (B * A u) (B v) = B v
  rw [eq]; rfl

def score (A : D → X →L[ℝ] X) (ψ : X → ℝ) (r a : ℝ) (v : X) (u : D) :=
  r⁻¹ * (Real.log ‖A u v‖ + ψ (A u v) - ψ v) - a

variable [MeasurableSpace X] {A : D → X →L[ℝ] X} {ψ : X → ℝ} {r a K : ℝ}

structure Bias (ν : Measure D) (A : D → X →L[ℝ] X) (ψ : X → ℝ) (r a K : ℝ) : Prop where
  measurable : Measurable ψ
  bound : ∀ v, |ψ v| ≤ K
  projective : ∀ c : ℝ, c ≠ 0 → ∀ v, ψ (c • v) = ψ v
  center : ∀ v : X, ‖v‖ = 1 → (∫ u, score A ψ r a v u ∂ν) = 0

variable [FiniteDimensional ℝ X] [BorelSpace X]
  [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]

theorem apply_measurable : Measurable (fun t : (X →L[ℝ] X) × X => t.1 t.2) :=
  (continuous_fst.clm_apply continuous_snd).measurable

theorem Bias.score_measurable (b : Bias ν A ψ r a K) (m : Measurable A) :
    Measurable (fun p : X × D => score A ψ r a p.1 p.2) := by
  have app : Measurable (fun p : X × D => A p.2 p.1) :=
    apply_measurable.comp ((m.comp measurable_snd).prodMk measurable_fst)
  exact (measurable_const.mul (((app.norm.log).add (b.measurable.comp app)).sub
    (b.measurable.comp measurable_fst))).sub measurable_const

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : Ω → D} {x : Ω → X}

theorem Bias.square (b : Bias ν A ψ r a K) (m : Measurable A) (moment : MatrixMoment ν A)
    (law : MeasurePreserving d μ ν) (mx : Measurable x) (unit : ∀ᵐ ω ∂μ, ‖x ω‖ = 1) :
    MemLp (fun ω => score A ψ r a (x ω) (d ω)) 2 μ := by
  have app : Measurable (fun ω => A (d ω) (x ω)) :=
    apply_measurable.comp ((m.comp law.measurable).prodMk mx)
  obtain ⟨c,mc,ae⟩ := moment
  have log : MemLp (fun ω => Real.log ‖A (d ω) (x ω)‖) 2 μ := by
    apply (mc.comp_measurePreserving law).mono' app.norm.log.aestronglyMeasurable
    filter_upwards [unit,law.quasiMeasurePreserving.ae ae] with ω hv ha
    rw [Real.norm_eq_abs]
    exact ha.unit_bound hv
  have shift {z : Ω → X} (mz : Measurable z) : MemLp (fun ω => ψ (z ω)) 2 μ :=
    MemLp.of_bound (b.measurable.comp mz).aestronglyMeasurable K (Eventually.of_forall
      fun ω => by rw [Real.norm_eq_abs]; exact b.bound _)
  exact ((((log.add (shift app)).sub (shift mx)).const_mul r⁻¹).sub (memLp_const a))

end FlagRecovery.Barrier.Passage.Sharp
end
