import FieldTrials.Conversion
import FieldTrials.Exchange

/-! # The cost for any predetermined clock -/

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

section AtTime

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {K : ℕ → ℕ}
    {Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)}

variable {u q t l : ℕ} {b : ℕ → Block d} {z : ℕ}

variable [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    {G : Form d (Y × A)}

abbrev Sheet (Ω : Type*) (d k : ℕ) (J : Type*) [MeasurableSpace Ω] [MeasurableSpace J] :=
  Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) (Value d k J)

def disparity (R : Sheet Ω d k J) (p : Measure Ω) (x : Ω) :=
  |extra p R.coarse R.report x - extra p (physical R.report) (details R.report) x|

def FitsAt (Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)) (K : ℕ → ℕ)
    (p : ℕ → Measure Ω) (x : Ω) (β : ℝ) (u : ℕ → ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < K n,
    disparity ((Z n).probe j) (p (u ((Z n).start j) ((Z n).time j))) x ≤ ε*Angular.block β n

omit [Nonempty A] in
lemma one_history (B : Record μ v T a) (hX : BorelFrame X)
    (hg : BorelChanges U v a T) (he : MeasurableSet E)
    (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (η σ τ χ ε β : ℝ) (L : Read d k) (n : ℕ) (R : Data d)
    (i : ℕ) (hi : R.i ≤ i) (t : ℝ) :
    μ {x | ¬(x ∈ event X P v a T E C η σ τ χ ε β L n R (J := J) →
      disparity (probe B hX hg P L n R) (belief μ v (tape T a) i x) x ≤
        2*(toll d (Fintype.card J) (η*Angular.block β n)+t))} ≤ 4*mass (-t) := by
  obtain ⟨ha,hb⟩ := converted hc h η σ τ χ ε β L n R
  have hm := label_m B hX hg P L n R
  have hp : Measurable (physical (labelAt U X P v a T L n R)) :=
    measurable_fst.comp (measurable_snd.comp hm)
  simp only [disparity,← drop]
  exact deviation μ (past_m B i) (event_m B hX P he _ _ _ _ _ _ _ _ _ _ (J := J))
    (report_m hX R.coarse) hp hm (previous hi ha) (previous hi hb) t

end AtTime

section Histories

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {K : ℕ → ℕ}
    {Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)}

variable {u q t l : ℕ} {b : ℕ → Block d} {z : ℕ}

variable [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    {G : Form d (Y × A)}

omit [Nonempty A] in
theorem histories (B : Record μ v T a) (hX : BorelFrame X)
    (hg : BorelChanges U v a T) (he : MeasurableSet E)
    (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (hσ : 0 < σ) (hτ : χ < τ) (hβ : 0 < β) (L : Read d k)
    (u : ℕ → ℕ → ℕ) (hu : ∀ i j, i ≤ j → i ≤ u i j) :
    ∀ᵐ x ∂μ, ∀ (Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)) K,
      Admissible (register B hX hg P he hc h hσ hτ β L) x Z K →
      FitsAt Z K (beliefs μ v (tape T a) x) x β u := by
  let r := schedule B hX hg P L
  let arm := register B hX hg P he hc h hσ hτ β L
  let f (x : Ω) (R : Sheet Ω d k J) :=
    disparity R (belief μ v (tape T a) (u R.start R.stop) x) x
  let c (l n : ℕ) :=
    toll d (Fintype.card J) (prec d σ τ χ hσ hτ l*Angular.block β n)
  have hh (l : ℕ) := MeshCounts.together (N := many d) μ (fun n i t x ↦
    x ∈ arm.keep l n i → f x (r n i) ≤ 2*(c l n+t))
    (fun n i t ↦ by
      let R := use (decodeRow d n i)
      exact one_history B hX hg he hc h _ _ _ _ _ _ L n R _
        (R.early.trans (hu _ _ R.order)) t)
  filter_upwards [ae_all_iff.mpr hh] with x hx Z K ha ε hε
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  change accuracy l < ε/4 at hl
  have ha' := conversion_rates (Fintype.card J) Fintype.card_pos (margin d hσ hτ l) hβ
  have ht := FlagWindows.small (g := fun n ↦ priceAt n (many d n)) hβ
    (negligible hβ (Eventually.of_forall (polynomial d))) (by positivity : 0 < ε/4)
  filter_upwards [hx l,ha l,ha',ht] with n hn hn' hp hs j hj
  obtain ⟨i,hi,hi'⟩ := hn' j hj
  change f x ((Z n).probe j) ≤ _
  rw [hi]
  refine (hn i hi').trans ?_
  have hd : c l n ≤ accuracy l*Angular.block β n := max_le hp.1 hp.2
  linarith only [hd,hs,mul_le_mul_of_nonneg_right hl.le
    (Nat.cast_nonneg (α := ℝ) (Angular.block β n))]

end Histories

end FieldTrials
end
