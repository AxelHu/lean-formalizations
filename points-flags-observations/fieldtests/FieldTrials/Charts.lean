import LocalTiles.Application

/-! # The two coordinate systems and the retained events -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FieldTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials
open FlagWindows

section Charts

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

/-- The physical chart number and matrix can be measured from the
sample. The change of basis uses just the chart number and prefix. -/
structure Charts (d : ℕ) (Ω Y A J : Type*) [MeasurableSpace Ω] [MeasurableSpace J] where
  number : ℕ → Ω → J
  frame : ℕ → Ω → Frame d
  move : ∀ i, History Y A i → J → Frame d
  number_m : ∀ i, Measurable (number i)
  frame_m : ∀ i, BorelFrame (frame i)

variable (U : Charts d Ω Y A J)

def changeAt (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (i : ℕ) (x : Ω) :=
  U.move i (past v a T i x) (U.number i x)

def BorelChanges (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) :=
  ∀ i, BorelFrame (changeAt U v a T i)

structure CompactPair (g F X : Frame d) (C : ℝ) : Prop where
  orig : CutRecovery.Lower F
  agrees : ∃ P, ChartMove.Split (g*F) X P
  chart : Bound F C
  chartInv : Bound F⁻¹ C
  move : Bound g C
  moveInv : Bound g⁻¹ C

def Paired (X : Ω → Frame d) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (C : ℝ) (x : Ω) :=
  ∀ i, CompactPair (changeAt U v a T i x) (U.frame i x) (X (T^[i] x)) C

lemma bounded {g F Z : Frame d} {b : ℝ}
    (h : CompactPair g F Z C) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hz : Bound Z b) (hz' : Bound Z⁻¹ b) : Overlap g F Z (FlagTiles.factor d C*b) := by
  obtain ⟨P,hp⟩ := h.agrees
  refine ⟨h.orig,hp.lower,P,hp.product,hp.upper,ChartMove.upper_inv hp.upper,?_,?_⟩
  · have he : P = Z⁻¹ * (g*F) := by rw [hp.product,inv_mul_cancel_left]
    rw [he]
    exact (hz'.mul (h.move.mul h.chart hc) hb).mono (le_of_eq (by rw [FlagTiles.factor];ring))
  have he : P⁻¹ = (F⁻¹ * g⁻¹) * Z := by
    rw [← mul_inv_rev, hp.product, mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [he]
  exact ((h.chartInv.mul h.moveInv hc).mul hz (by positivity)).mono
    (le_of_eq (by rw [FlagTiles.factor];ring))

lemma overlap_mono {g F Z : Frame d} (h : Overlap g F Z C) (he : C ≤ D) : Overlap g F Z D := by
  obtain ⟨P,hp,hs⟩ := h.lift
  exact ⟨h.first,h.second,P,hp,hs.above,hs.inverse,hs.size.mono he,hs.back.mono he⟩

end Charts

section Restrict

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

def preciseAt (X : Ω → Frame d) (P : Plans d Y A) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (E : Set Ω) (C H : ℝ) (w : Block d) (i : ℕ) :=
  E ∩ {x | FlagTiles.factor d C * burden X (T^[i] x) ≤ exp H} ∩
    {x | power (bits (widths P v a T x i)) = w}

lemma bits_m : Measurable (bits (d := d)) := by
  have hl : Measurable FlagTiles.level :=
    Int.measurable_floor.comp (((continuous_abs.measurable.comp unitEntry_m).log.neg).div_const _)
  have h : Measurable (levels (d := d)) :=
    measurable_pi_lambda _ fun i ↦ hl.comp (measurable_pi_apply _)
  exact (measurable_of_countable (centered (d := d))).comp h

variable {E : Set Ω}

lemma precise_m (B : Record μ v T a) (hX : BorelFrame X)
    (P : Plans d Y A) (he : MeasurableSet E) (C H : ℝ) (w : Block d) (i : ℕ) :
    MeasurableSet (preciseAt X P v a T E C H w i) := by
  have ha : Measurable fun x ↦ widths P v a T x i :=
    measurable_pi_lambda _ fun j ↦ ((P i).lengths j).comp (past_m B _)
  have hm := (measurable_of_countable (power (d := d))).comp (bits_m.comp ha)
  exact (he.inter (measurableSet_le (measurable_const.mul ((burden_m hX).comp
    (B.shift.iterate i))) measurable_const)).inter (measurableSet_eq_fun hm measurable_const)

def Regular (U : Charts d Ω Y A J) (X : Ω → Frame d) (P : Plans d Y A)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (C : ℝ) (x : Ω) :=
  connected P X v a T x ∧ Paired U X v a T C x

omit [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] in
lemma previous {B V : Type*} {F : Ω → B} {G : Ω → V}
    (h : i ≤ j) (hp : MeshCounts.On E (past v a T i) F G H) :
    MeshCounts.On E (past v a T j) F G H := by
  intro p z
  let w : History Y A i := (p.1,fun t ↦ p.2 (Fin.castLE h t))
  obtain ⟨s,hs,he⟩ := hp w z
  refine ⟨s,hs,fun x hx hz ↦ he x ⟨?_,hx.2⟩ hz⟩
  have h₀ : past v a T j x = p := hx.1
  rw [show w = (p.1,fun t ↦ p.2 (Fin.castLE h t)) from rfl,← h₀]
  rfl

end Restrict

section Keep

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable {E : Set Ω}

lemma retained (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (hx : x ∈ preciseAt X P v a T E C H w i) :
    Carries ((P i).K (past v a T i x)) ((P i).s (past v a T i x))
      (U.move i (past v a T i x) (U.number i x)) (X x) (U.frame i x) (exp H) := by
  obtain ⟨hj,hg⟩ := h x hx.1.1
  exact ⟨X (T^[i] x),hj i,overlap_mono
    (bounded (hg i) hc (burden_nn _ _) (burden_bound _ _) (burden_inv _ _)) hx.1.2⟩

omit [MeasurableSpace Ω] in
lemma keep (hx : x ∈ E) {z : ℕ → Block d} (hs : Stable X T x z D ρ β)
    (P : Plans d Y A) (v : Ω → Y) (a : Ω → A) (C : ℝ)
    (hβ : 0 < β) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, (i:ℝ) ≤ D*n →
      x ∈ preciseAt X P v a T E C (η*Angular.block β n)
        (power (bits (widths P v a T x i))) i := by
  have hv : ∀ᶠ n in atTop, FlagTiles.factor d C * exp (η/2*Angular.block β n) <
      exp (η*Angular.block β n) := by
    let L := max 1 (FlagTiles.factor d C)
    have hl : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
    filter_upwards [FlagWindows.free hβ (log L) (by positivity : 0 < η/4),
      Angular.large_block hβ] with n hn hm
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right 1 _) (exp_pos _).le)
    change L * exp _ < _
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul hl.ne' (exp_pos _).ne',
      log_exp,log_exp]
    linarith only [hn,mul_pos hη hm.1]
  filter_upwards [hs (η/2) (by positivity),hv] with n hn hh i hi
  exact ⟨⟨hx,(mul_le_mul_of_nonneg_left (hn i hi).1
    (factor_nn d C)).trans hh.le⟩,rfl⟩

end Keep

end FieldTrials
end
