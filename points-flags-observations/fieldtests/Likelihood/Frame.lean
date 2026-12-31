import Likelihood.Directions

/-! # Measurable recovery of an adapted frame -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section SightAngles

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked LocalTest.Masked.Atlas LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {F : (ℕ → A) → Frame d}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
variable {C V : ℕ → Type*} [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (V a)]
    [∀ a, StandardBorelSpace (C a)] [∀ a, StandardBorelSpace (V a)]

/-- Only single-word geometric tests. A rate b for the raw list costs
an extra b in the exponent of the point dimension at the chosen scale. -/
def Strips (C V : ℕ → Type*) [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (V a)]
    (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (F : (ℕ → A) → Frame d) (s : ℝ) : Prop :=
  ∀ k h : Fin d, k.val + 1 = h.val → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ → ℕ) (P : ∀ a, Stage d (ℕ → A) Y (C a) (Fin (N a) → A) (V a))
      (ρ : ℕ → ℝ) (b η J : ℝ), 0 < η ∧ 5 * η < J ∧ Tendsto N atTop atTop ∧
      (∀ᶠ a in atTop, Sighting (P a) p v F k h δ (ρ a) s b η J) ∧
      Tendsto (fun a ↦ iid p (P a).goodᶜ) atTop (𝓝 0)

theorem Strips.angles (H : Strips C V p v F s) (hv : Measurable v)
    (hf : BorelFrame F) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) : AngleTests (iid p) hv F := by
  intro k h hk hz i j hij δ hd
  obtain ⟨N,P,ρ,b,η,J,hη,hJ,hN,ht,hg⟩ := H k h hk δ hd
  obtain ⟨ha,hq⟩ := prefix_bound hv hU he hm hi hs (lt_add_of_pos_right s hη)
  have he' : Tendsto (fun a ↦ iid p (pass p v (s+η) (N a))ᶜ) atTop (𝓝 0) := by
    refine discard (fun a ↦ pass_m p hv (s+η) (N a)) ?_
    filter_upwards [hq] with w hw
    exact hN.eventually hw
  have ha' := (mass_zero (neg_neg_of_pos hη)).comp hN
  have hb' := (mass_zero (sub_neg.mpr hJ)).comp hN
  have hlim := (hg.add ((hg.add ha').add he')).add hb'
  simp only [zero_add,Function.comp_def] at hlim
  unfold NoGap Measure.real
  refine (congrArg ENNReal.toReal (nonpos_iff_eq_zero.mp ?_)).trans ENNReal.toReal_zero
  apply ge_of_tendsto hlim
  filter_upwards [ht] with a hP
  exact hP.estimate hv hf hz hk hij hd (ha _)

end SightAngles

section SightFrame

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked LocalTest.Masked.Atlas LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {F : (ℕ → A) → Frame d}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
variable {C V : ℕ → Type*} [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (V a)]
    [∀ a, StandardBorelSpace (C a)] [∀ a, StandardBorelSpace (V a)]

variable {I : ℕ → Type*} [∀ a, MeasurableSpace (I a)] [∀ a, MeasurableEq (I a)]
    {N : ℕ → ℕ} {k : ℕ} {c : Rates k}

/-- The reference can be fixed, with a different subsequence of lengths
for each angular experiment. One first-letter cost is used at both depths. -/
theorem point_frame (hv : Measurable v) (hf : BorelFrame F)
    (hF : ∀ᵐ w ∂iid p, Lower (F w)) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal c.s) (hs : 0 ≤ c.s)
    (h₀ : 0 < k) (hk : k < d) (hc : 0 < c.margin)
    (hN : Tendsto N atTop atTop) (hg : Graphs I N p v F c)
    (h : Strips C V p v F c.s) :
    ∃ R : Y → Frame d, BorelFrame R ∧ ∀ᵐ w ∂iid p, F w = R (v w) := by
  have hz := (hg.across hN hv hU he hm hi hs).visible hv hf hF hc
  exact from_one_cut hf hF (h.angles hv hf hU he hm hi hs) h₀ hk hz

end SightFrame

end Likelihood
end
