import ReadingTransfer
import QuadDistances
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Every nonconstant quadratic has a uniformly accessible marked
reading on the fixed rational system. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

variable {K : Set Point} {p : ℝ} {g : Point → ℝ}

theorem smooth_quad (a : Rep g) : SmoothAtK K g := by
  have c : ContDiff ℝ 1 g := by
    obtain ⟨q,t,rfl⟩ := a
    unfold eval
    fun_prop
  exact fun _ _ => ⟨_, c.hasStrictFDerivAt one_ne_zero⟩

theorem bounded_quad (k : Attractor K) (a : Rep g) :
    ∃ R : ℝ, BoundedReading K g R := by
  obtain ⟨q,t,rfl⟩ := a
  apply Exists.intro (36*(39*‖q‖)+4)
  apply bounded_of_lip k (by positivity)
  intro x hx y hy
  rw [Real.dist_eq,add_sub_add_right_eq_sub]
  exact variation k q x hx y hy

theorem word_onto (w : Path) : Function.Surjective (word w) := by
  induction w with
  | nil => exact Function.surjective_id
  | cons i w ih => exact (onto i).comp ih

theorem reach_quad (k : Attractor K) (a : Rep g) (nc : ∃ x y, g x ≠ g y) :
    Reach K g := by
  obtain ⟨N,e,he,find⟩ := all_coeff k false
  refine ⟨N,?_⟩
  intro w
  obtain ⟨q,t,eq⟩ := a.precompose w
  have nz : q ≠ 0 := by
    rintro rfl
    obtain ⟨x,y,ne⟩ := nc
    obtain ⟨x,rfl⟩ := word_onto w x
    obtain ⟨y,rfl⟩ := word_onto w y
    change (g ∘ word w) x ≠ (g ∘ word w) y at ne
    rw [eq] at ne
    simp [eval] at ne
  obtain ⟨v,s,len,_,hs,h⟩ := find q nz
  refine ⟨v,len,smooth_quad (a.precompose _),?_,bounded_quad k (a.precompose _)⟩
  rw [Quad.append,← Function.comp_assoc,eq]
  refine ⟨s,e*‖q‖,hs,mul_pos he (norm_pos_iff.mpr nz),?_⟩
  intro x hx y hy f
  simp only [Function.comp_apply,mul_add,add_sub_add_right_eq_sub]
  exact h x hx y hy f

theorem exact_quad (k : Attractor K) (hp : Range p) (lin : LinearInput (source k hp))
    (a : Rep g) (nc : ∃ x y, g x ≠ g y) : ExactOne ((source k hp).map g) :=
  exact_reading k hp lin a.continuous.measurable (reach_quad k a nc)

end Critical.Cantor.Fibre
end
