import SpectralFrame

/-! The normalized right singular basis gives an isometry on
the output side, without making any choice inside tied eigenspaces
beyond the ordinary spectral theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral
open Module Matrix WithLp
variable {d : ℕ}

def diagonalOp (s : Fin d → ℝ) := (coordinates d).symm (Matrix.diagonal s)

theorem diagonal_coord (s : Fin d → ℝ) (x : Space d) (i : Fin d) :
    diagonalOp s x i = s i * x i := by
  rw [← coordinates_apply,diagonalOp,LinearEquiv.apply_symm_apply]
  exact Matrix.mulVec_diagonal s (ofLp x) i

theorem singular_axis (B : Op d) (inj : Function.Injective B) (i : Fin d) :
    Real.exp (logs d B i) = B.toLinearMap.singularValues i :=
  Real.exp_log (B.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp inj
    i (by rw [euclidean_rank]; exact i.isLt))

theorem ordered_logs (B : Op d) (inj : Function.Injective B) : Antitone (logs d B) := by
  intro i j h
  apply Real.log_le_log
  · exact B.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp inj
      j (by rw [euclidean_rank]; exact j.isLt)
  exact B.toLinearMap.singularValues_antitone h

theorem match_axis (B : Op d) (inj : Function.Injective B) :
    ∃ R : Frame d, ∀ x, ‖diagonalOp (Real.exp ∘ logs d B) (R.op x)‖ = ‖B x‖ := by
  let b := principal B (euclidean_rank d)
  let R : Frame d := ⟨(b.repr : Op d),b.repr.norm_map⟩
  refine ⟨R,fun x => ?_⟩
  have eq : diagonalOp (Real.exp ∘ logs d B) (R.op x) =
      b.repr (axial b B.toLinearMap.singularValues x) := by
    ext i
    rw [diagonal_coord,Function.comp_apply,singular_axis B inj]
    change _ * b.repr x i = _
    rw [b.repr_apply_apply,b.repr_apply_apply,axial_coord]
  rw [eq,b.repr.norm_map]
  exact (principal_norm B (euclidean_rank d) x).symm

theorem match_isometry {B C : Op d} (inj : Function.Injective B)
    (norm : ∀ x, ‖C x‖ = ‖B x‖) : ∃ L : Frame d, B = L.op * C := by
  have ic : Function.Injective C := by
    intro x y e
    apply inj
    rw [← sub_eq_zero,← map_sub,← norm_eq_zero,← norm,map_sub,e,sub_self,_root_.norm_zero]
  have r := regular ic
  have pres (x : Space d) : ‖(B * C.inverse) x‖ = ‖x‖ := by
    rw [ContinuousLinearMap.mul_apply,← norm,r.self_apply_inverse]
  refine ⟨⟨B*C.inverse,pres⟩,?_⟩
  change B = B * C.inverse * C
  rw [mul_assoc,show C.inverse * C = 1 from r.inverse_comp_self,mul_one]

theorem factorization (B : Op d) (inj : Function.Injective B) :
    ∃ L R : Frame d,
      coordinates d B = L.U * Matrix.diagonal (Real.exp ∘ logs d B) * R.U := by
  obtain ⟨R,h⟩ := match_axis B inj
  obtain ⟨L,e⟩ := match_isometry (C := diagonalOp (Real.exp ∘ logs d B) * R.op) inj h
  refine ⟨L,R,?_⟩
  conv_lhs => rw [e,coordinates_mul,coordinates_mul,diagonalOp,LinearEquiv.apply_symm_apply]
  rw [Matrix.mul_assoc]
  rfl

end Critical.Selected.Spectral
end
