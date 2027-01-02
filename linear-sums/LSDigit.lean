import LSMass
import LSUpper

/-! The finite digit lemma, with the constant before the minimum block length.
Input rates s and ε are in bits, while logarithms in the proof are natural. -/
open Finset
noncomputable section
namespace LinearSums

structure GoodDigit (as : List ℝ) (r : ℕ) (s ε C : ℝ) (b : ℕ) (D : Finset ℝ) : Prop where
  exists_digit : D.Nonempty
  values : ∀ z ∈ D, (0 ≤ z ∧ z < 1) ∧ ∃ i : ℤ, (2:ℝ)^b*z = i
  local_mass : ∀ P ⊆ D, ∀ t ≤ b, Short (2^t) P →
    (P.card : ℝ) * Real.exp ((s*Real.log 2)*t) ≤ C * D.card
  linear : ∀ ws : List ℝ, ws.length ≤ r → (∀ w ∈ ws, w ∈ as) →
    (count (2^b) (lin D ws) : ℝ) ≤ Real.exp (((s+ε)*Real.log 2)*b)

theorem shrink_initial (L : ℕ) (as : List ℝ) :
    ∃ p : ℕ, ∀ N : ℕ, ∀ x ∈ box L (initial p N) as, |x| ≤ 1/4 := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (4*radius as L)
    (by norm_num : (1:ℝ)<2)
  refine ⟨p,?_⟩
  intro N x hx
  have h := box_radius (by positivity) (initial_bound p N) as L x hx
  refine h.trans ?_
  rw [inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^p)]
  linarith

theorem pay_constant {c d : ℝ} (h : c < d) (A : ℝ) :
    ∃ N : ℕ, ∀ b ≥ N, c*b + A ≤ d*b := by
  obtain ⟨N,hN⟩ := exists_nat_gt (A / (d-c))
  refine ⟨N,?_⟩
  intro b hb
  have h' := hN.trans_le (Nat.cast_le.mpr hb)
  rw [div_lt_iff₀ (by linarith : 0 < d-c)] at h'
  linarith

/-- Single-scale support control for all words up to r, with intermediate mass
control for every interval. The finite list of weights may have repetitions.
Zero weights are dropped. -/
theorem finite_digit (as : List ℝ) (ha : ∀ a ∈ as, a ≠ 0) (r : ℕ)
    {s ε : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, ∃ b ≥ H, ∃ D : Finset ℝ,
      GoodDigit as r s ε C b D := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u := s*Real.log 2
  have hu : 0 < u := mul_pos hs hlog
  have hu' : u ≤ Real.log 2 := mul_le_of_le_one_left hlog.le hs'
  obtain ⟨L,hL,hq⟩ := side_choice u (ε * Real.log 2) (mul_pos he hlog) as.length
  obtain ⟨p,hp⟩ := shrink_initial L as
  let C₀ := p*Real.log 2+u
  let N₀ := 1*L^as.length
  have hC : 0 ≤ C₀ := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) hu.le
  refine ⟨massCost N₀ C₀ u, by unfold massCost; positivity,?_⟩
  intro H
  obtain ⟨j,hj⟩ := pay_constant hq (globalCost L r as)
  let N := H+j+2
  let E := box L (initial p N) as
  have hE : Small E N₀ := (initial_small _ _).box_bound _ _
  obtain ⟨b,hb,hcut,hpre⟩ := select_depth hu hu' hL as p N
  have hb' : H+j+2 ≤ b := by dsimp [N] at hb; omega
  have hT : (0:ℝ) < 2^b := by positivity
  refine ⟨b,by omega,digits (2^b) E,?_⟩
  constructor
  · exact (show E.Nonempty from ⟨_,hE.zero⟩).image _
  · intro z hz
    exact digit_range (by omega) (hp N) hz
  · intro P hP t ht h
    exact local_power hE hu hC hpre P hP t ht h
  · intro ws hr hw
    have hg := rounded_log (initial_small p N) as ws ha hL hr hw hT
    apply hg.trans
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hcut
      (show 0 ≤ slope L ^ as.length by unfold slope; positivity)
    have hlast := hj b (by omega)
    change slope L ^ as.length * logCount (2^b) E + globalCost L r as ≤ _
    unfold E u at *
    linarith

end LinearSums
