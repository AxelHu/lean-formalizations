import Fibres.Movement

/-! # Recovering one plane from actual word rows -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section AffineRow

open Matrix
variable {k m : ℕ} {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {q : Rates k} {n : ℕ} {η : ℝ} {u : Y → Block m}

structure Row (k : ℕ) (Y W : Type*) [MeasurableSpace Y] [MeasurableSpace W] where
  head : Y → Block k
  target : Y → ℝ
  linear : W → FirstCut.Square k
  offset : W → Block k
  slope : W → Block k
  intercept : W → ℝ
  head_m : Measurable head
  target_m : Measurable target
  slope_m : ∀ i, Measurable (fun w ↦ slope w i)
  intercept_m : Measurable intercept
  valid : Set W
  valid_m : MeasurableSet valid

namespace Row

variable (D : Row k Y W)

def fits (ε : ℝ) : Set (Y × W) :=
  {x | x.2 ∈ D.valid ∧ near ε (D.slope x.2) (D.intercept x.2) (D.head x.1) (D.target x.1)}

theorem fits_m (ε : ℝ) : MeasurableSet (D.fits ε) := by
  have h : Measurable (fun x : Y × W ↦ D.slope x.2 ⬝ᵥ D.head x.1) := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun i _ ↦ ((D.slope_m i).comp measurable_snd).mul
      (((measurable_pi_apply i).comp D.head_m).comp measurable_fst)
  have habs : Measurable (fun y : ℝ ↦ |y|) := continuous_abs.measurable
  exact (measurable_snd D.valid_m).inter (measurableSet_le (habs.comp
    ((D.target_m.comp measurable_fst).sub ((D.intercept_m.comp measurable_snd).add h)))
    measurable_const)

def Regular (u : Y → Block m) (q : Rates k) (η : ℝ) (n : ℕ) : Prop :=
  (∀ x y, ‖D.head x - D.head y‖ ≤ dist (u x) (u y)) ∧
  ∀ a ∈ D.valid, (q.scales η n).det ≤ |(D.linear a).det| ∧
    (∀ i, ∑ j, |D.linear a i j| ≤ exp ((-q.c+η)*n)) ∧
    2 * (∑ i, |D.slope a i|) ≤ exp (η*n)

end Row

end AffineRow

section RowModel

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}
variable [StandardBorelSpace A] [Nonempty A]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}
    {k m : ℕ} {q : Rates k} {u : Y → Block m} {T : Ξ × (ℕ → A) → Block k}
    {η δ : ℝ} {j : Fin k} {X : (ℕ → A) → ℝ} {S : Set (ℕ → A)}

open Matrix

def input (R : Ξ × A → Ξ) (T : Ξ × (ℕ → A) → Block k) (n : ℕ)
    (z : Ξ) (w : ℕ → A) := T (fresh R n (z,w))

omit [StandardBorelSpace A] [Nonempty A] in
lemma input_m (hR : Measurable R) (hT : Measurable T) (n : ℕ) (z : Ξ) :
    Measurable (input R T n z) :=
  hT.comp (((at_word hR n z).comp (measurable_takeWord n)).prodMk (measurable_tailSeq n))

namespace Row
variable (D : Row k Y (Fin n → A))

def Correct (v : (ℕ → A) → Y) (R : Ξ × A → Ξ) (T : Ξ × (ℕ → A) → Block k)
    (z : Ξ) (q : Rates k) (η δ : ℝ) (j : Fin k) (X : (ℕ → A) → ℝ)
    (w : ℕ → A) : Prop :=
  (v w,takeWord n w) ∈ D.fits (q.scales η n).width ∧
  |X w - D.slope (takeWord n w) j| ≤ δ ∧
  D.head (v w) = D.offset (takeWord n w) + D.linear (takeWord n w) *ᵥ input R T n z w

def survey (hR : Measurable R) (hT : Measurable T) (hu : Measurable u)
    (z : Ξ) (q : Rates k) (η : ℝ) (hS : MeasurableSet S) :
    Survey k (ℕ → A) Y (Fin n → A) (FirstCut.Address m) where
  sizes := q.scales η n
  good := S
  word := takeWord n
  label := index (Mesh.depth q.u n) ∘ u
  compatible := D.fits (q.scales η n).width
  head := D.head
  target := D.target
  input := input R T n z
  linear := D.linear
  slope := D.slope
  intercept := D.intercept
  good_m := hS
  word_m := measurable_takeWord _
  label_m := (index_m _).comp hu
  pass_m := D.fits_m _
  input_m := input_m hR hT _ _
  slope_m := D.slope_m

omit [StandardBorelSpace A] [Nonempty A] in
theorem geometry (hR : Measurable R) (hT : Measurable T) (hu : Measurable u)
    (hS : MeasurableSet S) (hq : q.u ≤ q.t) (h : D.Regular u q η n)
    (he : ∀ w ∈ S, D.Correct v R T z q η δ j X w) :
    (D.survey hR hT hu z q η hS).Geometry v := by
  refine Survey.geometry_of_rows _ hq rfl (u := u) rfl h.1 ?_
    (fun _ _ hx ↦ hx.2) (fun _ a hx ↦ (h.2 a hx.1).1)
    (fun _ a hx ↦ (h.2 a hx.1).2.1) (fun _ a hx ↦ (h.2 a hx.1).2.2)
  intro w hw x hx heq
  change takeWord n w = takeWord n x at heq
  change D.head _ - D.head _ = D.linear (takeWord n w) *ᵥ
    (input R T n z w - input R T n z x)
  rw [(he w hw).2.2,(he x hx).2.2,heq,add_sub_add_left_eq_sub,Matrix.mulVec_sub]

end Row

end RowModel

section PointRows

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}
variable [StandardBorelSpace A] [Nonempty A]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}
    {k m : ℕ} {q : Rates k} {u : Y → Block m} {T : Ξ × (ℕ → A) → Block k}
    {η δ : ℝ} {j : Fin k} {X : (ℕ → A) → ℝ} {S : Set (ℕ → A)}
variable {N : ℕ → ℕ}

def FitRows (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (u : Y → Block m) (R : Ξ × A → Ξ) (T : Ξ × (ℕ → A) → Block k)
    (N : ℕ → ℕ) (z : Ξ) (q : Rates k) (j : Fin k) (X : (ℕ → A) → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → q.loss * η < q.margin →
    ∃ (C : ∀ a, Row k Y (Fin (N a) → A)) (G : ℕ → Set (ℕ → A)),
      Mesh.Large (iid p) G ∧
      ∀ᶠ a in atTop, (C a).Regular u q η (N a) ∧
        ∀ w ∈ G a, (C a).Correct v R T z q η δ j X w

theorem FitRows.test (H : FitRows p v u R T N z q j X)
    (hu : Measurable u) (hR : Measurable R) (hT : Measurable T)
    (hq : q.u ≤ q.t) (hN : Tendsto N atTop atTop)
    (hp : Projected p R T (q.t-q.c) q.q N z) :
    Mesh.GraphTest p v (fun n ↦ index (Mesh.depth q.u n) ∘ u) q j X := by
  intro δ hδ η hη he
  obtain ⟨C,G,hg,hc⟩ := H δ hδ η hη he
  have hh := hg.inter (hp η hη)
  refine ⟨N,fun a ↦ (C a).survey hR hT hu z q η (hh.measurable a),hN,?_,hh.tendsto⟩
  filter_upwards [hc] with a ha
  have hw : ∀ w ∈ G a ∩ (Prod.mk z ⁻¹' guarded p R (fun _ ↦ ()) T
        (q.t - q.c + η) (η-q.q*(q.t - q.c + η)) (N a)),
      (C a).Correct v R T z q η δ j X w := fun w hx ↦ ha.2 w hx.1
  refine ⟨rfl,rfl,rfl,fun w hx ↦ ⟨(hw w hx).1,(hw w hx).2.1⟩,
    (C a).geometry hR hT hu _ hq ha.1 hw,?_⟩
  exact small_word (z := z) (n := N a) (r := Mesh.depth (q.t-q.c+η) (N a))
    hR hT (Mesh.depth_pos _ _) (fun _ h ↦ h.2) (fun _ _ ↦ rfl)

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable {d : ℕ} {F : Ξ × (ℕ → A) → Frame d}

def Rows (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (u : Y → Block m) (R : Ξ × A → Ξ) (T : Ξ × (ℕ → A) → Block k)
    (N : ℕ → ℕ) (z : Ξ) (q : Rates k) (F : Ξ × (ℕ → A) → Frame d) : Prop :=
  ∀ i j : Fin d, k ≤ i.val → ∀ hj : j.val < k,
    FitRows p v u R T N z q ⟨j.val,hj⟩ (fun w ↦ proj (F (z,w)) k i j)

theorem Rows.panels (H : Rows p v u R T N z q F)
    (hu : Measurable u) (hR : Measurable R) (hT : Measurable T)
    (hq : q.u ≤ q.t) (hN : Tendsto N atTop atTop)
    (hp : Projected p R T (q.t-q.c) q.q N z) :
    Mesh.Panels p v (fun w ↦ F (z,w)) (fun n ↦ index (Mesh.depth q.u n) ∘ u) q :=
  fun i j hi hj ↦ (H i j hi hj).test hu hR hT hq hN hp

end PointRows

end Fibres
end
