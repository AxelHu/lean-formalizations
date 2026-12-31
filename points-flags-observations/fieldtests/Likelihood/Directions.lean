import Likelihood.Sampling
import CutRecovery.Frames

/-! # Quantitative discrepancy in a neighboring flag direction -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Sight

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable {d : ℕ} {k h i j : Fin d} {F : Ω → Frame d}
    {δ ρ L J : ℝ} {l : ℝ≥0∞} {P : Stage d Ω B C W V}

/-- The first list uses only the prefix, the second also uses selected
tail coordinates. Neither is a set of exact conditional draws. -/
structure Sight (P : Stage d Ω B C W V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : Ω → B) (F : Ω → Frame d) (k h : Fin d) (δ ρ L J : ℝ) (l β : ℝ≥0∞) : Prop where
  align : P.Aligned b F k h
  angle : P.S.angle d ≤ δ
  radius : 0 ≤ ρ
  width : 2 * P.S.width d ≤ ρ * (δ * P.S.a)
  coarse : ∀ a : W, ∃ R : Finset C, R.card ≤ l ∧
    ∀ x ∈ P.good, P.word x = a → P.report (b x) ∈ R
  light : ∀ x ∈ P.good, μ (cell (P.report ∘ b) (P.report (b x))) ≤ β
  fine : ∀ᵐ z ∂μ.map P.extra, P.Short b L z
  spread : ∀ᵐ z ∂μ.map P.extra, ∀ y : ℝ,
    posterior μ P.extra id z {x ∈ P.good | |(P.tail x).val h k - y| ≤ ρ} ≤ mass (-J)

variable [StandardBorelSpace V] [StandardBorelSpace C]
    (hb : Measurable b) (hf : BorelFrame F) (Z : Readout μ b F h.val)

include hf in
theorem Sight.coarsened (H : Sight P μ b F k h δ ρ L J l β)
    (hk : k.val + 1 = h.val) (he : Edge k h i j) (hd : 0 < δ) :
    redraw μ (P.report_m.comp hb) P.word ((P.strip hb hf Z k i j).test b δ (P.S.width d)) ≤
      mass (L-J) := by
  letI := upgradeStandardBorel C
  let T := P.strip hb hf Z k i j
  have hc : ∀ᵐ z ∂μ.map T.extra, T.Chart b P.S.a (mass L) z := by
    filter_upwards [H.fine] with z hz
    exact P.chart hb hf Z hk i j H.align hz
  have hs : T.Spread μ ρ (mass (-J)) := by
    filter_upwards [H.spread] with z hz
    intro y
    apply le_trans _ (hz y)
    exact measure_mono fun x hx ↦ ⟨hx.1.1,hx.2⟩
  have ht := Trial.listed (P.fits hb hf Z hk he H.align H.angle) hd P.S.pos
    H.radius H.width hc hs
  rw [sub_eq_add_neg,← mass_mul]
  exact average (posterior μ (T.report ∘ b) T.word) T.extra_m
    (T.report_m.comp hb) (T.test_m hb δ _) ht

end Sight

section Compass

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable {d : ℕ} {k h i j : Fin d} {F : Ω → Frame d}
    {δ ρ L J : ℝ} {l : ℝ≥0∞} {P : Stage d Ω B C W V}

variable [StandardBorelSpace V] [StandardBorelSpace C] [StandardBorelSpace B]
    {T : Set Ω}

theorem Sight.pair (H : Sight P μ b F k h δ ρ L J l β)
    (hb : Measurable b) (hf : BorelFrame F) (hv : Visible μ b F h.val)
    (hk : k.val + 1 = h.val) (he : Edge k h i j) (hd : 0 < δ)
    (ht : MeasurableSet T) (hc : Ceiling μ b P.word T (μ.map P.word) M) (K : ℝ≥0∞) :
    redraw μ hb id {p | 3 * δ ≤ |direction (F p.1) k h i j - direction (F p.2) k h i j|} ≤
      μ P.goodᶜ + (μ P.goodᶜ + l * K⁻¹ + μ Tᶜ) + M * (K * β * mass (L-J)) := by
  letI := upgradeStandardBorel C
  obtain ⟨Z⟩ := hv.reader
  let R := P.strip hb hf Z k i j
  have hsize : μ R.goodᶜ = μ P.goodᶜ := by
    apply measure_congr
    filter_upwards [Z.sound] with x hx
    have hx' : x ∈ Z.correct := hx
    change (x ∈ (P.good ∩ Z.correct)ᶜ) = (x ∈ P.goodᶜ)
    simp only [mem_compl_iff,mem_inter_iff,hx',and_true]
  have h₁ := P.fits hb hf Z hk he H.align H.angle
  have h₂ := Sight.coarsened hb hf Z H hk he hd
  rw [← hsize]
  refine le_trans (substitute (l := l) (β := β) hb P.word_m (P.report_m.comp hb)
    (fun x y h ↦ congrArg P.report h) R.good_m ht (R.test_m hb δ (P.S.width d)) hc
    ?_ (fun x hx ↦ H.light x hx.1) K ?_) (add_le_add le_rfl
      (mul_le_mul_right (mul_le_mul_right h₂ _) _))
  · intro a
    obtain ⟨E,hE,hh⟩ := H.coarse a
    exact ⟨E,hE,fun x hx ↦ hh x hx.1⟩
  intro x hx y hy heq hz
  refine Trial.both h₁ hx hy heq.symm ?_
  rw [abs_sub_comm]
  exact hz

end Compass

section Absorb

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked LocalTest.Masked.Atlas LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {k h i j : Fin d} {F : (ℕ → A) → Frame d}
    {δ ρ L J η b : ℝ}
    {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]

omit [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y] in
lemma ceiling (hv : Measurable v) (ha : (iid p).map (pair v n) ≪ prior p v n) (r : ℝ) :
    Ceiling (iid p) v (takeWord n) (pass p v r n)
      ((iid p).map (takeWord n)) (mass (r * n)) :=
  ceiling_of_density hv (by fun_prop) ha (ae_of_all _ (fun _ hx ↦ hx))

lemma cancel_list (b η : ℝ) (n : ℕ) :
    mass ((b+η)*n) * (mass ((b+2*η)*n))⁻¹ = mass (-η*n) := by
  rw [mass_inv,mass_mul]
  congr 1
  ring

lemma cancel_rates (s b η J : ℝ) (n : ℕ) :
    mass ((s+η)*n) * (mass ((b+2*η)*n) * mass ((η-(s+b))*n) * mass (η*n-J*n)) =
      mass ((5*η-J)*n) := by
  simp only [mass_mul]
  congr 1
  ring

def Sighting (P : Stage d (ℕ → A) Y C (Fin n → A) V)
    (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (F : (ℕ → A) → Frame d) (k h : Fin d) (δ ρ s b η J : ℝ) :=
  P.word = takeWord n ∧ Sight P (iid p) v F k h δ ρ (η*n) (J*n)
    (mass ((b+η)*n)) (mass ((η-(s+b))*n))

end Absorb

section SightBound

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked LocalTest.Masked.Atlas LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {k h i j : Fin d} {F : (ℕ → A) → Frame d}
    {δ ρ L J η b : ℝ}
    {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
    [Nonempty A] [StandardBorelSpace A] [StandardBorelSpace Y]

variable [StandardBorelSpace C] [StandardBorelSpace V]
    {P : Stage d (ℕ → A) Y C (Fin n → A) V}

theorem Sighting.estimate (H : Sighting P p v F k h δ ρ s b η J)
    (hv : Measurable v) (hf : BorelFrame F) (hz : Visible (iid p) v F h.val)
    (hk : k.val + 1 = h.val) (he : Edge k h i j) (hd : 0 < δ)
    (ha : (iid p).map (pair v n) ≪ prior p v n) :
    redraw (iid p) hv id {z | 3 * δ ≤ |direction (F z.1) k h i j -
      direction (F z.2) k h i j|} ≤
      iid p P.goodᶜ + (iid p P.goodᶜ + mass (-η*n) + iid p (pass p v (s+η) n)ᶜ) +
        mass ((5*η-J)*n) := by
  have hc : Ceiling (iid p) v P.word (pass p v (s+η) n)
      ((iid p).map P.word) (mass ((s+η)*n)) := by
    rw [H.1]
    exact ceiling hv ha _
  have hl := H.2.pair hv hf hz hk he hd (pass_m p hv _ _) hc (mass ((b+2*η)*n))
  rw [cancel_list,cancel_rates] at hl
  exact hl

end SightBound

end Likelihood
end
