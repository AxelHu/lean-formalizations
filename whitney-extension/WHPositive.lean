import WHNecessity
import WHTransfer

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open scoped ContDiff
namespace Weight
variable (w : Weight)

/-- Only a right interval and lower bounds at its left endpoint are
    requested. A different function is allowed at every scale. -/
def MajorizesJet (p : ℕ → ℝ) (h : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (U : Set ℝ) (T B : ℝ), 0 < T ∧ 0 < B ∧ IsOpen U ∧
    Icc 0 T ⊆ U ∧ ContDiffOn ℝ ∞ f U ∧
    (∀ j, ∀ t ∈ Icc 0 T, |iteratedDeriv j f t| ≤ B * h^j * w.M j) ∧
    ∀ j, p j ≤ iteratedDeriv j f 0

theorem majorant_bound {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    {h : ℝ} (hh : 0 < h) (hf : w.MajorizesJet p h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, p n ≤ C * (16*h)^n * w.L n := by
  obtain ⟨f,U,T,B,hT,hB,hU,hi,hs,hb,hp'⟩ := hf
  obtain ⟨m,hm⟩ := w.exists_tail (show 0 < T*(16*h) by positivity)
  apply Selection.full_bound (c := 3*B) w.L_pos (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop m] with n hn
  have hr := w.R_anti.antitone (show m ≤ n-1 by omega)
  have hsub : Icc 0 (w.spanLength h n) ⊆ Icc 0 T :=
    Icc_subset_Icc_right ((div_le_iff₀ (by positivity)).mpr (hr.trans hm.le))
  exact w.positive_estimate (by omega) hB hh hU (hsub.trans hi) hs
    (fun j t ht => hb j t (hsub ht)) (hp n) (fun j => (hp j).trans (hp' j)) (hp' n)

theorem majorant_smaller {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hf : ∀ h, 0 < h → w.MajorizesJet p h) : Smaller p w.L := by
  intro a ha
  have h : 0 < a/32 := by positivity
  obtain ⟨C,_,hc⟩ := w.majorant_bound hp h (hf _ h)
  exact Selection.geometric_absorb (show 0 < 16*(a/32) by positivity)
    (by linarith) (fun j => (w.L_pos j).le) hc

end Weight

end MixedWhitney
