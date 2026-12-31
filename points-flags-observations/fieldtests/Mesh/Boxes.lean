import FirstCut.Charts

/-! # Grid covers for thickened images of arbitrary boxes -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section Patch

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

/-- A parallelepiped with given upper bounds on its side radii. -/
def patch (o : Block d) (A : Fin m → Block d) (x : Block m) : Block d :=
  o + ∑ i, x i • A i

lemma patch_bound (o : Block d) {A : Fin m → Block d} (hA : ∀ i, ‖A i‖ ≤ 1)
    {x y : Block m} {r : ℝ} (h : dist x y < r) :
    dist (patch o A x) (patch o A y) ≤ m*r := by
  rw [patch,patch,dist_add_left,dist_eq_norm,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ r) ?_) (by simp)
  intro i _
  rw [← sub_smul,norm_smul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hA i)).trans
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist x y i).trans h.le

def width (c : Block m) (η : ℝ) (n : ℕ) : Block m := fun i ↦ exp ((η-c i)*n)

def depth (t : ℝ) (n : ℕ) : ℝ := exp (-t*n)

def gaps (c : Block m) (t : ℝ) : Block m := fun i ↦ max (t-c i) 0

def payment (c : Block m) (t : ℝ) := ∑ i, gaps c t i

def meshSize (m : ℕ) (t : ℝ) (n : ℕ) := depth t n / (m+1:ℝ)

lemma depth_pos (t : ℝ) (n : ℕ) : 0 < depth t n := exp_pos _

lemma size_pos (m : ℕ) (t : ℝ) (n : ℕ) : 0 < meshSize m t n :=
  div_pos (depth_pos t n) (by positivity)

lemma fit {A : Fin m → Block d} (o : Block d) (hA : ∀ i, ‖A i‖ ≤ 1)
    (x y : Block m) (h : dist x y < meshSize m t n) :
    dist (patch o A x) (patch o A y) ≤ depth t n := by
  apply (patch_bound o hA h).trans
  have hh : 0 < (m+1:ℝ) := by positivity
  rw [meshSize,← mul_div_assoc,div_le_iff₀ hh]
  linarith [depth_pos t n]

end Patch

section SideLengths

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

/-- Slack spent on a single direction. -/
def slackRate (m : ℕ) (η : ℝ) := η / (4*(m+1:ℝ))

lemma room (m : ℕ) (hη : 0 < η) :
    0 < slackRate m η ∧ m * (2*slackRate m η) < η := by
  have hp : 0 < 4*(m+1:ℝ) := by positivity
  unfold slackRate
  refine ⟨div_pos hη hp,?_⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hp]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hη.le]

lemma widths (c : Block m) (t : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ i, width c η n i / meshSize m t n ≤ exp ((gaps c t i + 2*η)*n) := by
  have ht := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη)
  filter_upwards [ht.eventually (eventually_ge_atTop ((m:ℝ)+1))] with n hn
  intro i
  change (m:ℝ)+1 ≤ exp (η*n) at hn
  rw [width,meshSize,depth,div_div_eq_mul_div,div_le_iff₀ (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [show t-c i ≤ gaps c t i from le_max_left _ _])
    (Nat.cast_nonneg _)

/-- The total rate for the list of cells met by a single patch. -/
theorem grid_room (c : Block m) (t : ℝ) (d : ℕ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ENNReal.ofReal (gridCost d (meshSize m t n)
      (width c (slackRate m η) n)) ≤ mass ((payment c t + η)*n) := by
  let R : Rates 0 := ⟨t,0,0,-payment c t,0,0,0⟩
  have he : R.boxes = payment c t := by simp [Rates.boxes,R]
  obtain ⟨hs,hb⟩ := room m hη
  have h := R.grid_room d (gaps c t) (fun i ↦ le_max_right _ _)
    (le_of_eq he.symm) (by positivity) hb
  filter_upwards [h,widths c t hs] with n hn hw
  have H := hn _ _ (size_pos m t n) (fun _ ↦ (exp_pos _).le) hw
  rw [Rates.scales,he] at H
  exact H

end SideLengths

section BoxList

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

/-- A subset of a thickened box. The directions can be oblique or even repeated.
No measurable choice of directions is part of the definition. -/
def Box (c : Block m) (t δ : ℝ) (n : ℕ) (S : Set (Block d)) : Prop :=
  ∃ (o : Block d) (A : Fin m → Block d), (∀ i, ‖A i‖ ≤ 1) ∧
    ∀ z ∈ S, ∃ x : Block m, (∀ i, |x i| ≤ width c δ n i) ∧
      dist z (patch o A x) ≤ depth t n

lemma Box.mono {S T : Set (Block d)} (h : Box c t η n S)
    (hT : T ⊆ S) : Box c t η n T := by
  obtain ⟨o,A,ha,hf⟩ := h
  exact ⟨o,A,ha,fun z hz ↦ hf z (hT hz)⟩

lemma empty_box (c : Block m) (t δ : ℝ) (n d : ℕ) : Box c t δ n (∅ : Set (Block d)) :=
  ⟨0,0,fun _ ↦ by simp,fun _ hz ↦ hz.elim⟩

theorem boxes (c : Block m) (t : ℝ) (d : ℕ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ S : Set (Block d), Box c t (slackRate m η) n S →
      ∃ R : Finset (FirstCut.Address d), (R.card:ℝ≥0∞) ≤ mass ((payment c t + η)*n) ∧
        ∀ z ∈ S, index (depth t n) z ∈ R := by
  filter_upwards [grid_room c t d hη] with n hn
  rintro S ⟨o,A,ha,h⟩
  obtain ⟨R,hR,hw⟩ := tube_list (depth_pos t n) (size_pos m t n) (width c (slackRate m η) n)
    (fun _ ↦ (exp_pos _).le) (patch o A) (fit o ha)
  refine ⟨R,?_,fun z hz ↦ hw z (h z hz)⟩
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_le_ofReal hR).trans hn

lemma payment_zero (h : ∀ i, t ≤ c i) : payment c t = 0 := by
  unfold payment gaps
  exact Finset.sum_eq_zero (fun i _ ↦ max_eq_right (sub_nonpos.mpr (h i)))

end BoxList

end Mesh
end
