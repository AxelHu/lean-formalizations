import SpectralProduct

/-! A leading frame input in the original Euclidean space. Signs are
free. Only the a.s. existence of a converging choice is used, with
no measurable selection of singular frames. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

open Module
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : I → E →L[ℝ] E} {k d : ℕ}

def Leading (T : I → E →L[ℝ] E) (k : ℕ) (s : ℕ → I) :=
  ∃ v : Fin k → E, Orthonormal ℝ v ∧
    ∃ u r : ℕ → Fin k → E, Tendsto u atTop (𝓝 v) ∧
      ∀ n, Orthonormal ℝ (r n) ∧ ∀ i : Fin k,
        prefixMap T s n (r n i) = (prefixMap T s n).toLinearMap.singularValues i • u n i

theorem pairing {B : E →L[ℝ] E} (b : Function.Injective B)
    (hk : k ≤ finrank ℝ E) {u r : Fin k → E} (v : Orthonormal ℝ r)
    (pair : ∀ i : Fin k, B (r i) = B.toLinearMap.singularValues i • u i)
    (x : Form E k) :
    |x u| * ‖pull k B‖ ≤ ‖pull k B x‖ := by
  have l := (pull k B x).le_opNorm r
  have j : B ∘ r = fun i : Fin k => B.toLinearMap.singularValues i • u i := funext pair
  rw [pull_apply,j,x.map_smul_univ,smul_eq_mul,norm_mul] at l
  simp only [v.norm_eq_one,Finset.prod_const_one,mul_one,Real.norm_eq_abs] at l
  rw [mul_comm,euclidean_volume b hk,singularProduct,← Fin.prod_univ_eq_prod_range]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans l

variable [MeasurableSpace I] {p : Measure I} [IsProbabilityMeasure p]

def Avoids (p : Measure I) [IsProbabilityMeasure p] (x : (ℤ → I) → Form E k) :=
  ∀ v : Fin k → E, Orthonormal ℝ v → ∀ᵐ w ∂Tape.Law p, x w v ≠ 0

theorem Leading.detected {s : ℕ → I} (a : Leading T k s) (hk : k ≤ finrank ℝ E)
    (inj : ∀ i, Function.Injective (T i)) {x : (ℤ → I) → Form E k} (avoid : Avoids p x) :
    ∀ᵐ w ∂Tape.Law p, Detected (exterior T k) s (x w) := by
  obtain ⟨v,mv,u,r,lim,pair⟩ := a
  filter_upwards [avoid v mv] with w hw
  have pos := abs_pos.mpr hw
  apply detected_of_lower (half_pos pos)
  have t : Tendsto (fun n => |x w (u n)|) atTop (𝓝 |x w v|) :=
    ((x w).toContinuousMultilinearMap.cont.continuousAt.tendsto.comp lim).abs
  filter_upwards [t.eventually (lt_mem_nhds (half_lt_self pos))] with n hn
  rw [prefix_pull]
  exact (mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _)).trans
    (pairing (prefix_injective inj s n) hk (pair n).1 (pair n).2 _)

end Critical.Selected.Spectral
end
