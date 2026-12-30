import Rectangle
import Shells

/-!
The two-coordinate energy inequality, expressed in mesh units.
The majorant controls every finite list, independently of how
the list is chosen. Its integral is taken against the actual
cutoff law, of mass at most one.
-/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Filter Function

variable {A S Q : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Q]
  {μ : Measure S} {ν : Measure Q} {ρ : Measure A}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

def base (μ : Measure S) (X Y : S → ℝ) (u v : Sample) := square μ (phase X Y u v)

theorem sliced {X Y : S → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (first : IntervalMass μ X a) (second : IntervalMass μ Y b)
    (hm : μ.real univ ≤ 1)
    (G : Sample → Sample → ℝ) (nn : ∀ u v, 0 ≤ G u v)
    {s δ : ℝ} (sp : 0 ≤ s) (dp : 0 ≤ δ)
    (low : ∀ u ∈ lowBand s, ∀ v, G u v ≤ 1)
    (high : ∀ u ∉ lowBand s, ∀ v, G u v ≤ δ) :
    (∫ u, ∫ v, base μ X Y u v * G u v ∂samples ∂samples) ≤
      48 * (2*s*b + δ*a) := by
  have horizontal (v : Sample) :
      (∫ u, base μ X Y u v ∂samples) ≤ 48*a :=
    slice hx (hy.const_mul (freq v)) ap first hm
  have vertical (u : Sample) :
      (∫ v, base μ X Y u v ∂samples) ≤ 48*b := by
    have h := slice hy (hx.const_mul (freq u)) bp second hm
    refine Eq.trans_le ?_ h
    apply integral_congr_ae
    filter_upwards with v
    unfold base phase
    rw [show (fun x => freq u * X x + freq v * Y x) =
        (fun x => freq v * Y x + freq u * X x) by funext x; exact add_comm _ _]
  have i : Integrable (uncurry (base μ X Y)) freqLaw := square_int (phase_meas hx hy)
  have h := split (base μ X Y) G (lowBand s) (low_meas s) i
      (fun _ _ => square_nonneg _) nn dp horizontal vertical low high
  rw [probReal_univ] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right (low_prob sp) bp])

def shiftedPhase (P R : A → Q → ℝ) (u v : Sample) (t : A) := phase (P t) (R t) u v

theorem moving_meas {P R : A → Q → ℝ}
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R)) (u v : Sample) :
    Measurable (uncurry (shiftedPhase P R u v)) :=
  (hp.const_mul (freq u)).add (hr.const_mul (freq v))

def response (ν : Measure Q) (ρ : Measure A) (P R : A → Q → ℝ) (u v : Sample) :=
  ∫ t, square ν (shiftedPhase P R u v t) ∂ρ

theorem separated {X Y : S → ℝ} {P R : A → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R))
    {a b s e c : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b) (sp : 0 ≤ s) (ep : 0 ≤ e) (cp : 0 ≤ c)
    (first : IntervalMass μ X a) (second : IntervalMass μ Y b)
    (hm : μ.real univ ≤ 1) (hn : ν.real univ ≤ 1) (hd : ρ.real univ ≤ 1)
    (escape : ∀ u ∉ lowBand s, ∀ v : Sample, ∀ y : Q, ∃ E : Set Q,
      MeasurableSet E ∧ ν.real E ≤ e ∧
      ∀ x ∉ E, kernel ρ (shiftedPhase P R u v) y x ≤ c) :
    (∫ u, ∫ v, base μ X Y u v * response ν ρ P R u v ∂samples ∂samples) ≤
      48 * (2*s*b + (e+c)*a) := by
  refine sliced hx hy ap bp first second hm _
    (fun _ _ => integral_nonneg (fun _ => square_nonneg _)) sp (add_nonneg ep cp)
    (fun u _ v => phase_trivial (moving_meas hp hr u v) hn hd) ?_
  intro u hu v
  choose E hE he hc using escape u hu v
  exact phase_bound (moving_meas hp hr u v) hn hd E hE ep cp he hc

def combined (X Y : S → ℝ) (P R : A → Q → ℝ) (t : A)
    (w : Frequencies) (z : S × Q) : ℝ :=
  phase (fun z => X z.1 + P t z.2) (fun z => Y z.1 + R t z.2) w.1 w.2 z

theorem combined_meas {X Y : S → ℝ} {P R : A → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R)) :
    Measurable (uncurry (fun tw : A × Frequencies => combined X Y P R tw.1 tw.2)) := by
  have i : Measurable (fun z : (A × Frequencies) × (S × Q) => X z.2.1 + P z.1.1 z.2.2) :=
    (hx.comp (measurable_fst.comp measurable_snd)).add (hp.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have j : Measurable (fun z : (A × Frequencies) × (S × Q) => Y z.2.1 + R z.1.1 z.2.2) :=
    (hy.comp (measurable_fst.comp measurable_snd)).add (hr.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  exact ((freq_meas.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul i).add
    ((freq_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).mul j)

end FlagRecovery.Energy
