import ReadingStop
import QuadVariation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The rescaled linear parts lie in a fixed compact ball. At the same
time each word sends the extreme chord into the forward cone, with a
quantitative lower bound in the first coordinate. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

theorem add_word (w : Path) (x y : Point) :
    word w (x+y) - word w 0 = word w x - word w 0 + (word w y - word w 0) := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    have e := sub_eq_iff_eq_add.mp ih
    ext j
    cases i <;> fin_cases j <;> simp [word,branch,left,right,drift,e] <;> ring

theorem smul_word (w : Path) (c : ℝ) (x : Point) :
    word w (c • x) - word w 0 = c • (word w x - word w 0) := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    have e := sub_eq_iff_eq_add.mp ih
    ext j
    cases i <;> fin_cases j <;> simp [word,branch,left,right,drift,e] <;> ring

def partLin (w : Path) : Point →L[ℝ] Point :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun x => word w x - word w 0
       map_add' := add_word w
       map_smul' := smul_word w } : Point →ₗ[ℝ] Point))

theorem partLin_apply (w : Path) (x : Point) :
    partLin w x = word w x - word w 0 := rfl

def atScale (w : Path) (n : ℕ) : Point →L[ℝ] Point :=
  (zoom n)⁻¹ • partLin w

theorem lin_bound {n : ℕ} {w : Path} (hw : Stop n w) :
    atScale w n ∈ closedBall 0 3 := by
  rw [mem_closedBall,dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [atScale,ContinuousLinearMap.smul_apply,norm_smul,norm_inv,
    Real.norm_of_nonneg (zoom_pos n).le,inv_mul_le_iff₀ (zoom_pos n),
    partLin_apply,← dist_eq_norm,← dist_zero_right x]
  have a := mul_le_mul_of_nonneg_right hw.2 (dist_nonneg (x := x) (y := 0))
  linarith only [diameter w x 0,a]

theorem spread (w : Path) :
    Forward (word w 0) (word w endPoint) ∧ size w ≤ word w endPoint 0 - word w 0 0 := by
  obtain ⟨b,c,pa,pb,pc,_,_,row⟩ := top_row w
  have d : size w ≤ word w endPoint 0 - word w 0 0 := by
    rw [row]
    norm_num [endPoint]
    linarith only [pa,pb,pc]
  obtain ⟨a,l,r,L,R⟩ := column (show Cone endPoint 0 by norm_num [Cone,endPoint]) w
  refine ⟨⟨by linarith only [d,pa],?_,?_⟩,d⟩
  · rw [abs_of_nonneg l]
    linarith only [a,L]
  rw [abs_of_nonneg r]
  linarith only [a,R]

variable {K : Set Point} {g : Point → ℝ} {e s : ℝ}

/-- A marked cone cylinder may be reflected when the sign is negative. -/
def Marked (K : Set Point) (g : Point → ℝ) :=
  ∃ s e : ℝ, |s| = 1 ∧ 0 < e ∧ Rises K (fun x => s*g x) e

theorem lower_chord (k : Attractor K)
    (rise : Rises K (fun x => s*g x) e) (he : 0 < e)
    {w : Path} {n : ℕ} (hw : Stop n w) :
    e/2 ≤ s * ((g (word w endPoint)-g (word w 0))/zoom n) := by
  obtain ⟨c,d⟩ := spread w
  have b := rise _ (k.in_word w k.start) _ (k.in_word w k.finish) c
  rw [← mul_div_assoc,le_div_iff₀ (zoom_pos n)]
  linarith only [b,mul_le_mul_of_nonneg_left (hw.1.trans d) he.le]

end Critical.Cantor.Fibre
end
