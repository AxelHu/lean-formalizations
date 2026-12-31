import FieldTrials.Charts

/-! # Times and centered dyadics fixed before sampling -/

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

section Indices

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

abbrev Quad (d n : ℕ) := Double d n × Double d n

def many (d n : ℕ) := Fintype.card (Quad d n)

def decodeRow (d n : ℕ) : Fin (many d n) ≃ Quad d n := (Fintype.equivFin _).symm

lemma polynomial (d n : ℕ) : many d n + 1 ≤ (n+2)^(8*(3*d+1)) := by
  rw [many,Fintype.card_prod]
  change count d n * count d n + 1 ≤ _
  have he : (n+2)^(8*(3*d+1)) = ((n+2)^(4*(3*d+1)))^2 := by
    rw [← pow_mul]
    congr 1
    ring
  rw [he]
  refine le_trans ?_ (Nat.pow_le_pow_left (poly d n) _)
  nlinarith

structure Data (d : ℕ) where
  i : ℕ
  start : ℕ
  stop : ℕ
  early : i ≤ start
  order : start ≤ stop
  first : Block d
  coarse : Block d
  fine : Block d
  other : Block d

def use (r : Quad d n) : Data d where
  i := min r.1.1.1.val (min r.1.2.1.val r.2.1.1.val)
  start := min r.1.2.1.val r.2.1.1.val
  stop := r.2.1.1.val
  early := min_le_right _ _
  order := min_le_right _ _
  first := power (code r.1.1)
  coarse := power (code r.1.2)
  fine := power (code r.2.1)
  other := power (code r.2.2)

def atPath (w : ℕ → Block d) {i l t : ℕ} (hi : i ≤ l) (hl : l ≤ t) (u q : ℕ) :
    Data d where
  i := i
  start := l
  stop := t
  early := hi
  order := hl
  first := power (bits (w i))
  coarse := power (bits (w t))
  fine := power (bits (w u))
  other := power (bits (w q))

lemma indexed {l t u q : ℕ} {w : ℕ → Block d}
    (hz : ∀ k ≤ n^2, short (n^2) (bits (w k)))
    (hi : i ≤ l) (hl : l ≤ t) (ht : t ≤ u) (hq : q ≤ u) (hu : u ≤ n^2) :
    ∃ j, use (decodeRow d n j) = atPath w hi hl u q := by
  let r : Quad d n := ((index (by omega : i ≤ n^2) (hz i (by omega)),
    index (by omega : l ≤ n^2) (hz t (by omega))),
    index (by omega : t ≤ n^2) (hz u hu),index hu (hz q (by omega)))
  refine ⟨(decodeRow d n).symm r,?_⟩
  rw [Equiv.apply_symm_apply]
  dsimp only [use, r, FlagWindows.index, atPath,code]
  simp only [min_eq_left hl,min_eq_left hi]
  rfl

end Indices

section Route

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable {R : Data d} [Fintype J] [MeasurableSingletonClass J]

/-- Selectors use only the proposed row and the ambient scale. The
entire selection is fixed before measuring probabilities. -/
structure Read (d k : ℕ) where
  sections : ℕ → Data d → LocalTiles.SectionList d k
  size : ℕ → Data d → Fin k → ℝ

def Suitable (L : Read d k) (β χ : ℝ) :=
  ∀ᶠ n in atTop, ∀ R i, exp (-χ*Angular.block β n) ≤ L.size n R i

abbrev Value (d k : ℕ) (J : Type*) :=
  FlagTiles.Label d × ((J × FlagTiles.Label d) × (Fin k → ℤ))

def labelAt (U : Charts d Ω Y A J) (X : Ω → Frame d) (P : Plans d Y A)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (L : Read d k) (n : ℕ) (R : Data d) :
    Ω → Value d k J :=
  LocalTiles.group (past v a T R.i) (P R.i).K (P R.i).s (U.move R.i) (U.number R.i)
    X (U.frame R.i) R.other (relative_width R.coarse R.first)
    (L.sections n R) (L.size n R)

omit [Fintype J] [MeasurableSingletonClass J] in
lemma label_m (B : Record μ v T a) (hX : BorelFrame X) (hg : BorelChanges U v a T)
    (P : Plans d Y A) (L : Read d k) (n : ℕ) (R : Data d) :
    Measurable (labelAt U X P v a T L n R) :=
  LocalTiles.group_m _ _ _ _ (P := (P R.i).K) (a := (P R.i).s) (g := U.move R.i)
    (v := past v a T R.i) (fun i j ↦ ((P R.i).axes i j).comp (past_m B R.i))
    (fun j ↦ ((P R.i).lengths j).comp (past_m B _)) (hg R.i) (U.number_m R.i)
      hX (U.frame_m R.i)

def probe (B : Record μ v T a) (hX : BorelFrame X) (hg : BorelChanges U v a T)
    (P : Plans d Y A) (L : Read d k) (n : ℕ) (R : Data d) :
    Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) (Value d k J) where
  start := R.start
  stop := R.stop
  le := R.order
  coarse := report X R.coarse
  fine := report X R.fine
  report := labelAt U X P v a T L n R
  base_m := report_m hX _
  fine_m := report_m hX _
  label_m := label_m B hX hg P L n R

def schedule (B : Record μ v T a) (hX : BorelFrame X) (hg : BorelChanges U v a T)
    (P : Plans d Y A) (L : Read d k) :
    Schedule d Ω (Value d k J) (many d) :=
  fun n i ↦ probe B hX hg P L n (use (decodeRow d n i))

end Route

end FieldTrials
end
