import LocalTiles.Polynomial
import LocalTiles.Physical
import LocalTiles.Anchor

/-! # Reading sections at the current normalized coordinate -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Measurements

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

variable {R : ℝ}

lemma continuous_blind (J : Pattern d) : Continuous (blind J) := by
  apply continuous_matrix
  intro i j
  by_cases h : j < i ∧ ¬J i j
  · simp only [blind_at,if_pos h]
    exact continuous_id.matrix_elem _ _
  simp only [blind_at,if_neg h]
  exact continuous_const

theorem continuous_sweep (J : Pattern d) (n : ℕ) : Continuous (fun A ↦ sweep J A n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_const.sub ((continuous_blind J).comp
      ((continuous_id.sub continuous_const).mul ih))

theorem continuous_project (J : Pattern d) : Continuous (project J) :=
  continuous_id.mul (continuous_sweep J d)

variable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Frame d}
    {k : ℕ}

structure SectionList (d k : ℕ) where
  observed : Fin k → Pattern d
  row : Fin k → Fin d
  col : Fin k → Fin d

def sections (S : SectionList d k) (X : Frame d) (i : Fin k) :=
  project (S.observed i) X.val (S.row i) (S.col i)

lemma sections_m (S : SectionList d k) (hF : BorelFrame F) :
    Measurable fun x ↦ sections S (F x) := by
  letI : MeasurableSpace (Mat d) := borel _
  haveI : BorelSpace (Mat d) := ⟨rfl⟩
  exact measurable_pi_lambda _ fun i ↦
    ((continuous_project (S.observed i)).matrix_elem (S.row i) (S.col i)).measurable.comp
      ((intoMatrix d).comp (observe_m hF))

lemma picture_norm (X Y : Frame d) :
    ‖X.val-Y.val‖ ≤ dist (picture X) (picture Y) := by
  refine (Matrix.norm_le_iff dist_nonneg).mpr fun i j ↦ ?_
  rw [Real.norm_eq_abs, Matrix.sub_apply]
  have h := (dist_pi_le_iff dist_nonneg).mp
    (le_refl (dist (picture X) (picture Y))) i
  exact (Real.dist_eq _ _).symm.le.trans ((dist_pi_le_iff dist_nonneg).mp h j)

theorem section_bound (S : SectionList d k) (hX : Bound X R) (hY : Bound Y R)
    (hr : 0 ≤ R) (i : Fin k) :
    |sections S X i - sections S Y i| ≤
      amp d R (d+1) * dist (picture X) (picture Y) := by
  have he := project_error (S.observed i)
    ((small_iff hr).mpr hX) ((small_iff hr).mpr hY)
  exact ((ChartMove.entry _ (S.row i) (S.col i)).trans he).trans
    (mul_le_mul_of_nonneg_left (picture_norm X Y) (amp_pos _ hr _).le)

end Measurements

section Current

variable {Ω E J : Type*}
    {d k : ℕ} {X F : Ω → Frame d} {B : Set Ω} {v : Ω → E}
    {P : E → Frame d} {a : E → Block d}
    {l : Ω → J} {g : E → J → Frame d}
    {s t u w : Block d} {C H A δ : ℝ}
    {z : Ω → Fin k → ℝ} {r : Fin k → ℝ}

variable {q : Block d} {α : ℝ}
open ChartMove

def normalized (v : Ω → E) (P : E → Frame d) (a : E → Block d)
    (g : E → J → Frame d) (l : Ω → J) (X F : Ω → Frame d) (t : Block d) (x : Ω) :=
  point (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) t

def width (d : ℕ) (C δ : ℝ) :=
  amp d (chartBound d C) (d+1) * spanBound d C δ

def readings (v : Ω → E) (P : E → Frame d) (a : E → Block d)
    (g : E → J → Frame d) (l : Ω → J) (X F : Ω → Frame d) (t : Block d)
    (S : SectionList d k) (x : Ω) := sections S (normalized v P a g l X F t x)

lemma current_bound (S : SectionList d k)
    (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) C)
    (hg : ∀ x ∈ B, Gap u (stack (a (v x)) t) δ)
    (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (ht : Fading t α) (hα : 0 ≤ α) (he : anchorLimit d α C ≤ 1/2)
    {x y : Ω} (hx : x ∈ B) (hy : y ∈ B) (hv : v x = v y)
    (hm : report X u x = report X u y) (ha : address l F t x = address l F t y)
    (i : Fin k) :
    |readings v P a g l X F t S x i - readings v P a g l X F t S y i| ≤ width d C δ := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj ha
  have hy' := h y hy
  rw [← hv,← hl] at hy'
  have hb := LocalTiles.movement (h x hx) hy' hm hr (hg x hx) hd hc ht hα he
  have hx' := (reconstruct (h x hx) hc ht hα he).2.2.2
  have hy'' := (reconstruct hy' hc ht hα he).2.2.2
  simp only [readings,normalized,← hv,← hl]
  exact (section_bound S hx' hy'' (chart_nn _ _) i).trans
    (mul_le_mul_of_nonneg_left hb (amp_pos _ (chart_nn _ _) _).le)

lemma current_list (S : SectionList d k)
    (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) C)
    (hg : ∀ x ∈ B, Gap u (stack (a (v x)) t) δ)
    (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (ht : Fading t α) (hα : 0 ≤ α) (he : anchorLimit d α C ≤ 1/2)
    (hr : ∀ i, 0 < r i) (hw : ∀ i, width d C δ < r i) :
    MeshCounts.On B v (pair (report X u) (address l F t))
      (fun x ↦ bins r (readings v P a g l X F t S x)) (LocalTiles.allowance k) := by
  apply bins_count hr
  intro x hx y hy hv hp i
  obtain ⟨hm,ha⟩ := Prod.mk.inj hp
  exact (current_bound S h hg hc hd ht hα he hx hy hv hm ha i).trans_lt (hw i)

end Current

end LocalTiles
end
