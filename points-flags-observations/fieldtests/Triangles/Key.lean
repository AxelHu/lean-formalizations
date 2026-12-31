import Triangles.Along
import Triangles.Plan

/-! # Two-way decoding in the initial coordinates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Triangles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

section Backward

open Matrix

variable {d l : ℕ} {W : Type*} [MeasurableSpace W]
    {D : Form d W} {w : W} {z y : Block d}

def send (hl : l ≤ d) (D : Form d W) (w : W) (z : Block l) :=
  start hl (D.b w) + headBlock hl (D.K w) (D.s w) *ᵥ z

def takeBack (hl : l ≤ d) (D : Form d W) (w : W) (y : Block l) : Block l :=
  fun i ↦ (headBlock hl (D.K w)⁻¹ 1 *ᵥ (y-start hl (D.b w))) i /
    D.s w (Fin.castLE hl i)

theorem sent (hl : l ≤ d) (hk : CutRecovery.Lower (D.K w)) (he : y = D.evaluate w z) :
    start hl y = send hl D w (start hl z) :=
  leading hl hk he

theorem taken (hl : l ≤ d) (hk : CutRecovery.Lower (D.K w))
    (hn : ∀ i, D.s w i ≠ 0) (he : y = D.evaluate w z) :
    start hl z = takeBack hl D w (start hl y) := by
  have ht : CutRecovery.Lower ((D.K w)⁻¹) := ⟨hk.right,hk.left,hk.counit,hk.unit⟩
  have h : diagonal (D.s w) *ᵥ z =
      (0 : Block d) + (((D.K w)⁻¹).val * diagonal (1 : Block d)) *ᵥ (y - D.b w) := by
    rw [he,Form.evaluate,Form.linear,add_sub_cancel_left]
    change _ = 0 + ((D.K w).inv * _) *ᵥ _
    have h₁ : diagonal (1 : Block d) = (1 : Atlas.Square (Fin d)) := by simp
    simp only [h₁,Matrix.mul_one,zero_add,Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul]
  have ha := leading hl ht h
  have h₀ : start hl (0 : Block d) = 0 := rfl
  rw [h₀,zero_add] at ha
  funext i
  apply (eq_div_iff (hn (Fin.castLE hl i))).mpr
  change z (Fin.castLE hl i) * D.s w (Fin.castLE hl i) =
    (headBlock hl (D.K w)⁻¹ 1 *ᵥ start hl (y - D.b w)) i
  rw [← ha,mul_comm]
  change _ = (diagonal (D.s w) *ᵥ z) (Fin.castLE hl i)
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

end Backward

section ReadStep

open Matrix

variable {d l : ℕ} {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
    {w : Ω → W} {u : Ω → Block l}

lemma start_m (hl : l ≤ d) {F : Ω → Block d} (hF : Measurable F) :
    Measurable (fun x ↦ start hl (F x)) :=
  measurable_pi_lambda _ fun j ↦ (measurable_pi_apply (Fin.castLE hl j)).comp hF

lemma sent_m (hl : l ≤ d) (D : Form d W) (hw : Measurable w) (hu : Measurable u) :
    Measurable (fun x ↦ send hl D (w x) (u x)) := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  simp only [send,Pi.add_apply,Matrix.mulVec,dotProduct]
  apply ((D.offsets (Fin.castLE hl i)).comp hw).add
  exact Finset.measurable_fun_sum _ fun j _ ↦
    ((D.leading_m hl i j).comp hw).mul ((measurable_pi_apply j).comp hu)

lemma taken_m (hl : l ≤ d) (D : Form d W) (hw : Measurable w) (hu : Measurable u) :
    Measurable (fun x ↦ takeBack hl D (w x) (u x)) := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  simp only [takeBack,Matrix.mulVec,dotProduct,Pi.sub_apply,headBlock,Matrix.submatrix_apply,
    Matrix.mul_diagonal,Pi.one_apply,mul_one]
  apply Measurable.div _ ((D.lengths (Fin.castLE hl i)).comp hw)
  exact Finset.measurable_fun_sum _ fun j _ ↦
    ((D.axes.inverse (Fin.castLE hl i) (Fin.castLE hl j)).comp hw).mul
      (((measurable_pi_apply j).comp hu).sub ((D.offsets (Fin.castLE hl j)).comp hw))

end ReadStep

section HeadChart

open Fibres

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {v : (ℕ → A) → Y} {R : Ξ × A → Ξ} {x : Ξ} {d k l : ℕ}
    {f : Ξ × Y → Block d} {c : Block d} {X : Ξ × (ℕ → A) → Frame d}
    {N : ℕ → ℕ} {q : Rates k} {t g r L : ℝ}

variable {ν : Measure Ξ} [IsProbabilityMeasure ν] {B : Form d (Ξ × A)}
    {α : ℝ}
    {P : Ξ × A → Ξ}

/-- Keeping the affine head and the reference suffices to read either
state from the other state and the true first letter. -/
def headChart (hl : l ≤ d) (hR : Measurable R) (hP : Measurable P)
    (hi : ∀ᵐ x ∂ν.prod (iid p), P (R (x.1,letter x),letter x) = x.1)
    (hf : Measurable f) (hv : Measurable v)
    (he : ∀ᵐ z ∂ν.prod (iid p), StepAt B R X (point f v) z) :
    Chart ν p R (key (head hl f v)) where
  observable := key_m (head_m hl hf hv)
  read := Prod.fst
  map_read := measurable_fst
  seed := Eventually.of_forall fun _ ↦ rfl
  push z := (P (z.1.1,z.2), send hl B (P (z.1.1,z.2),z.2) z.1.2)
  map_push := by
    have hw : Measurable (fun z : (Ξ × Block l) × A ↦ P (z.1.1,z.2)) :=
      hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact hw.prodMk (sent_m hl B (hw.prodMk measurable_snd) (measurable_snd.comp measurable_fst))
  forward := by
    filter_upwards [he,hi] with x hx hi'
    change (_,head hl f v x) = (P (R (x.1,letter x),letter x),
      send hl B (P (R (x.1,letter x),letter x),letter x) (head hl f v (walk R x)))
    rw [hi']
    exact Prod.ext rfl (sent (D := B) (w := now x) hl hx.link.word hx.point)
  pull z := (R (z.1.1,z.2), takeBack hl B (z.1.1,z.2) z.1.2)
  map_pull := by
    have hw : Measurable (fun z : (Ξ × Block l) × A ↦ (z.1.1,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (hR.comp hw).prodMk (taken_m hl B hw (measurable_snd.comp measurable_fst))
  backward := by
    filter_upwards [he] with x hx
    exact Prod.ext rfl (taken (D := B) (w := now x) hl hx.link.word hx.link.nz hx.point)

end HeadChart

end Triangles
end
