import SharpTurn
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
## The dual family

Transposition reverses products, preserves their norms exactly, and swaps
the two children of each triangular splitting.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

abbrev Covec (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

variable {I J G V X Y : Type*}
   [NormedAddCommGroup V] [NormedSpace ℝ V]
   [NormedAddCommGroup X] [NormedSpace ℝ X]
   [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def transpose (T : V →L[ℝ] X) : Covec X →L[ℝ] Covec V :=
  (ContinuousLinearMap.compL ℝ V X ℝ).flip T

theorem continuous_transpose : Continuous (transpose (V := V) (X := X)) :=
  (ContinuousLinearMap.compL ℝ V X ℝ).flip.continuous

theorem transpose_apply (T : V →L[ℝ] X) (f : Covec X) (v : V) :
    transpose T f v = f (T v) := rfl

theorem transpose_norm (T : V →L[ℝ] X) : ‖transpose T‖ = ‖T‖ := by
  refine le_antisymm ((transpose T).opNorm_le_bound (norm_nonneg T) fun f => ?_)
    (T.opNorm_le_bound (norm_nonneg (transpose T)) fun v => ?_)
  · rw [mul_comm]
    exact f.opNorm_comp_le T
  · obtain ⟨f, le, eq⟩ := exists_dual_vector'' ℝ (T v)
    calc
      ‖T v‖ = ‖transpose T f v‖ := by rw [transpose_apply,eq,Real.norm_eq_abs]; exact (abs_norm _).symm
      _ ≤ ‖transpose T f‖ * ‖v‖ := (transpose T f).le_opNorm v
      _ ≤ ‖transpose T‖ * ‖v‖ := by
        gcongr
        exact ((transpose T).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg (transpose T)) le)

theorem transpose_inj [FiniteDimensional ℝ V] {A : V →L[ℝ] V}
    (h : Function.Injective A) : Function.Injective (transpose A) := by
  intro f g eq
  ext v
  obtain ⟨w,rfl⟩ := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp h v
  exact DFunLike.congr_fun eq w

theorem transpose_prod (T : I → V →L[ℝ] V) (u : List I) :
    prodOp (transpose ∘ T) u.reverse = transpose (prodOp T u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.reverse_cons,prod_append,ih]
    rfl

def dualSplit {T : I → V →L[ℝ] V} {R : I → X →L[ℝ] X} {Q : I → Y →L[ℝ] Y}
    (e : Extension T R Q) :
    Extension (transpose ∘ T) (transpose ∘ Q) (transpose ∘ R) where
  fst := transpose e.right
  snd := transpose e.left
  left := transpose e.snd
  right := transpose e.fst
  left_id f := by ext y; simp only [transpose_apply,e.right_id]
  right_id f := by ext x; simp only [transpose_apply,e.left_id]
  split f := by
    ext v
    change f (e.right (e.snd v)) + f (e.left (e.fst v)) = f v
    rw [add_comm,← map_add,e.split]
  on_left i f := by
    ext v
    exact congrArg f (e.on_right i v)
  on_right i f := by
    ext x
    exact congrArg f (e.on_left i x)

variable {W : J → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]

def dualFamily (T : ∀ j, I → W j →L[ℝ] W j) (j : J) := transpose ∘ T j

theorem Second.dual [MeasurableSpace I] {p : Measure I} {m : I → ℝ}
    [∀ j, FiniteDimensional ℝ (W j)] {T : ∀ j, I → W j →L[ℝ] W j}
    (h : Second p T m) : Second p (dualFamily T) m where
  measurable := h.measurable
  square := h.square
  nonneg := h.nonneg
  inj j i := transpose_inj (h.inj j i)
  up j i := by simpa [dualFamily,height,transpose_norm] using h.up j i
  inv j i := by
    obtain ⟨U,inj,eq,up⟩ := h.inv j i
    refine ⟨transpose U,transpose_inj inj,?_,by simpa [height,transpose_norm] using up⟩
    ext f v
    change f (T j i (U v)) = f v
    refine congrArg f (inj ?_)
    change (U * T j i) (U v) = U v
    rw [eq]; rfl

end FlagRecovery.Barrier.Passage.Sharp
end
