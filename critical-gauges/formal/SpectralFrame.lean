import SpectralMomentInput
import FlagGeometry

/-! The compact parameter space for the two singular frames.
Every frame acts by a real Euclidean isometry. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral
open Module Matrix WithLp
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Op (d : ℕ) := Space d →L[ℝ] Space d
variable {d : ℕ}

theorem euclidean_rank (d : ℕ) : finrank ℝ (Space d) = d := by
  simp [Space]

def frames (d : ℕ) := {U : Op d | ∀ x, ‖U x‖ = ‖x‖}

theorem frames_compact (d : ℕ) : IsCompact (frames d) := by
  have cl : IsClosed (frames d) := by
    simp only [frames,Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_id.clm_apply continuous_const).norm continuous_const
  apply (isCompact_closedBall (0 : Op d) 1).of_isClosed_subset cl
  intro U h
  rw [mem_closedBall,dist_zero_right]
  apply U.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact (h x).le

def Frame (d : ℕ) := ↥(frames d)

instance : MetricSpace (Frame d) := inferInstanceAs (MetricSpace ↥(frames d))
instance : CompactSpace (Frame d) := isCompact_iff_compactSpace.mp (frames_compact d)
instance : Nonempty (Frame d) := ⟨⟨1,fun _ => rfl⟩⟩
instance : MeasurableSpace (Frame d) := borel _
instance : BorelSpace (Frame d) := ⟨rfl⟩

def Frame.op (U : Frame d) : Op d := U.val

theorem Frame.norm (U : Frame d) (x : Space d) : ‖U.op x‖ = ‖x‖ := U.property x

theorem Frame.continuous : Continuous (op (d := d)) := continuous_subtype_val

def coordinates (d : ℕ) : Op d ≃ₗ[ℝ] Cuts.Mat d :=
  LinearMap.toContinuousLinearMap.symm.trans Matrix.toEuclideanLin.symm

def Frame.U (V : Frame d) := coordinates d V.op

theorem Frame.continuous_U : Continuous (U (d := d)) :=
  (coordinates d).toLinearMap.continuous_of_finiteDimensional.comp continuous

theorem coordinates_apply (T : Op d) (x : Space d) :
    Matrix.toEuclideanLin (coordinates d T) x = T x := by
  rw [coordinates,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem mul_apply (U V : Cuts.Mat d) (x : Space d) :
    Matrix.toEuclideanLin (U * V) x =
      Matrix.toEuclideanLin U (Matrix.toEuclideanLin V x) := by
  change toLp 2 ((U*V) *ᵥ ofLp x) = toLp 2 (U *ᵥ (V *ᵥ ofLp x))
  rw [Matrix.mulVec_mulVec]

theorem coordinates_mul (A B : Op d) : coordinates d (A*B) = coordinates d A * coordinates d B := by
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  rw [coordinates_apply,mul_apply,coordinates_apply,coordinates_apply]
  rfl

theorem Frame.orthogonal (V : Frame d) : V.Uᵀ * V.U = 1 := by
  let f : Space d →ₗᵢ[ℝ] Space d := ⟨V.op.toLinearMap,V.norm⟩
  have u : Matrix.toEuclideanLin V.U = f.toLinearMap :=
    LinearMap.ext (coordinates_apply V.op)
  have tr : V.Uᵀ = V.U.conjTranspose := by ext; simp
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  rw [mul_apply,tr,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,u]
  change (f.adjoint.comp f.toLinearMap) x = toLp 2 ((1 : Cuts.Mat d) *ᵥ ofLp x)
  rw [f.adjoint_comp_self',Matrix.one_mulVec]
  rfl

end Critical.Selected.Spectral
end
