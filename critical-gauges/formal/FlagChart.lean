import OpenCell
import AffineGeometry

/-! Left multiplication commutes with taking the span of any selected
columns. The resulting cover uses one coordinate per distinct root. -/
noncomputable section
open Module Matrix Set
namespace Critical.Selected.Cuts
variable {d m : ℕ} (K : Cuts d)

theorem plane_mul (S : Set (Fin d)) (A B : Mat d) :
    plane S (A * B) = Submodule.map A.mulVecLin (plane S B) := by
  unfold plane
  rw [Submodule.map_span, Set.image_image]
  rfl

def levelsOf (k : K.levels) := initial d k.val
def flag (W : Mat d) := fun k : K.levels => plane (K.levelsOf k) W

theorem cell_action {W : Mat d} (ok : K.good W) (A : Mat d) :
    K.flag (A * W) = K.flag (A * chartMatrix K.roots (K.coords W)) := by
  funext k
  simp only [flag,levelsOf,plane_mul,K.cell_planes ok k.property]

theorem reindex_chart {E : Type*} [MetricSpace E] {X : Set E} {k L : ℝ}
    {a : K.roots → ℝ} (e : Fin m ≃ K.roots)
    (chart : scaledChart X k L a) :
    scaledChart X k L (a ∘ e) := by
  obtain ⟨x,b,f⟩ := chart
  refine ⟨fun y => x y ∘ e,fun y i => b y (e i),?_⟩
  intro y z t bound
  apply f
  intro i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using bound (e.symm i)

variable {E : Type*} [MetricSpace E]
def readChart (obs : (K.levels → Submodule ℝ (Fin d → ℝ)) → E)
    (A : Mat d) (z : K.roots → ℝ) :=
  obs (K.flag (A * chartMatrix K.roots z))

theorem cover (obs : (K.levels → Submodule ℝ (Fin d → ℝ)) → E)
    {k L : ℝ} (B : Mat d) {a : Fin d → ℝ} (anti : Antitone a)
    (lip : decoder (K.readChart obs B) k L)
    (e : Fin m ≃ K.roots) {X : Set E}
    (inside : ∀ y ∈ X, ∃ W ∈ K.cell k,
      obs (K.flag (B * diagonal (fun i => Real.exp (a i)) * W)) = y) :
    scaledChart X k L (rootCost K.roots a ∘ e) := by
  apply K.reindex_chart e
  apply flag_chart _ K.levelsOf B obs (fun i => anti (K.below i).le) lip
  intro y hy
  obtain ⟨W,⟨ok,small⟩,eq⟩ := inside y hy
  rw [K.cell_action ok] at eq
  exact ⟨K.coords W,fun i => (small i).le,eq⟩

end Critical.Selected.Cuts
