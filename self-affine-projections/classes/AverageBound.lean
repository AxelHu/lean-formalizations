import CellAverage

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


theorem contract (h : G.Valid μ) (hQ : Q ∈ G.levels n) (hn : n ≤ L)
    {f g : α → ℝ} (hf : IntegrableOn f Q μ) (hg : G.flat L g) :
    (∫ x in Q, |G.project μ L f x - g x| ∂μ) ≤ ∫ x in Q, |f x - g x| ∂μ := by
  have hi := hg.integrable h hQ hn
  have he : IntegrableOn (fun x => |f x - g x|) Q μ := (hf.sub hi).abs
  rw [← full_integral h hQ hn ((G.flat_project μ L f).error hg), split_integral hQ hn he]
  apply Finset.sum_le_sum
  intro A ha
  obtain ⟨ha',hs⟩ := mem_sub.mp ha
  have hpos := h.pos L A ha'
  have hsub : (∫ x in A, g x ∂μ) = μ.real A * g (G.pick L A) := by
    rw [setIntegral_congr_fun (g:=fun _ => g (G.pick L A)) (G.meas L A ha')
      (fun x hx => hg A ha' x hx _ (picked ha')), setIntegral_const,smul_eq_mul]
  have hnorm := norm_integral_le_integral_norm (μ:=μ.restrict A) (fun x => f x - g x)
  simp only [Real.norm_eq_abs] at hnorm
  rw [integral_sub (hf.mono_set hs) (hi.mono_set hs), hsub] at hnorm
  rw [project_on f ha' (picked ha'), ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub,
    mul_div_cancel₀ _ hpos.ne']
  exact hnorm

/-- The canonical conditional averages cost at most a factor two relative
to any approximating function constant on the descendants. -/
theorem error_bound (h : G.Valid μ) (hQ : Q ∈ G.levels n) (hn : n ≤ L)
    {f g : α → ℝ} (hf : IntegrableOn f Q μ) (hg : G.flat L g) :
    (∫ x in Q, |G.project μ L f x - f x| ∂μ) ≤ 2 * ∫ x in Q, |f x - g x| ∂μ := by
  have hi := hg.integrable h hQ hn
  have hp := (G.flat_project μ L f).integrable h hQ hn
  have hd : IntegrableOn (fun x => |G.project μ L f x - f x|) Q μ := (hp.sub hf).abs
  have ha : IntegrableOn (fun x => |G.project μ L f x - g x|) Q μ := (hp.sub hi).abs
  have hb : IntegrableOn (fun x => |f x - g x|) Q μ := (hf.sub hi).abs
  have hs := setIntegral_mono_on hd (ha.add hb) (G.meas n Q hQ)
    (fun x _ => by
      dsimp only [Pi.add_apply]
      rw [abs_sub_comm (f x)]
      exact abs_sub_le _ _ _)
  simp only [Pi.add_apply] at hs
  rw [integral_add ha hb] at hs
  linarith [contract h hQ hn hf hg]

end Grid
end FlagRecovery.Density
