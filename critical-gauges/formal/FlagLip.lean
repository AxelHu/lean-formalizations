import FlagChart
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Local Lipschitz control of the smooth flag chart suffices simultaneously
for every left frame. -/
noncomputable section
open Set Metric
namespace Critical.Selected.Cuts
variable {d : ℕ} (K : Cuts d) {E R : Type*} [MetricSpace E]
  [MetricSpace R] [CompactSpace R]

theorem uniform_decoder (base : K.roots)
    (obs : (K.levels → Submodule ℝ (Fin d → ℝ)) → E)
    (U : R → Mat d)
    (lip : LocallyLipschitz (fun z : R × (K.roots → ℝ) => K.readChart obs (U z.1) z.2))
    (k : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r, decoder (K.readChart obs (U r)) (k+1) L := by
  let S := (univ : Set R) ×ˢ closedBall (0 : K.roots → ℝ) (k+1)
  have cp : IsCompact S := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨c,hc⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp
    lip.locallyLipschitzOn
  refine ⟨(c:ℝ)+1,by positivity,?_⟩
  intro r u v hu hv t h
  have nonneg := (norm_nonneg _).trans (h base)
  have sm (x : K.roots → ℝ) (hx : ∀ i, ‖x i‖ ≤ (k:ℝ)+1) : (r,x) ∈ S := by
    refine ⟨mem_univ _,?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)).mpr hx
  apply (hc.dist_le_mul _ (sm u hu) _ (sm v hv)).trans
  apply mul_le_mul (le_add_of_nonneg_right zero_le_one) _ dist_nonneg (by positivity)
  rw [Prod.dist_eq,dist_self,max_le_iff,dist_eq_norm]
  exact ⟨nonneg,(pi_norm_le_iff_of_nonneg nonneg).mpr h⟩

end Critical.Selected.Cuts
