import JetQuantitative

/-! The nonlinear reading theorem for the fixed system. Nonflat smooth
functions suffice. The analytic version only assumes analyticity on a
connected neighbourhood of K. All quantitative bounds also apply to
probabilities other than the critical one. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree Critical.Fine Projection

def AnalyticReading (K : Set Point) (g : Point → ℝ) :=
  ∃ U : Set Point, IsOpen U ∧ K ⊆ U ∧ AnalyticOnNhd ℝ g U ∧ IsPreconnected U ∧
    ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b

variable {K : Set Point} {g : Point → ℝ} {N : ℕ} {a C p : ℝ}

theorem analytic_windows (k : Attractor K) (h : AnalyticReading K g)
    (pa : 0 < a) (au : a < 1) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ Quantitative K g a c M β := by
  obtain ⟨_,op,incl,ana,conn,nc⟩ := h
  obtain ⟨f,d,agree,nf⟩ := nonflat_extension k op incl ana conn nc
  obtain ⟨N,C,pN,pC,ctrl⟩ := controlled k d nf
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := uniform_quantitative k pN pC pa au
  exact ⟨c,M,β,pc,pm,pb,(all f d ctrl).congr k (fun _ hx => (agree _ hx).eq_of_nhds)⟩

theorem critical_controlled (k : Attractor K) (bias : Centered p)
    (lin : LinearInput (source k bias.1)) (pN : 0 < N) (pC : 0 ≤ C) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ ∀ g, ContDiff ℝ ∞ g → Controlled N C g →
      ReadingLaw K (source k bias.1) c M β g := by
  have a : (1:ℝ)/8 ≤ p := bias.bracket.1
  have b : (1:ℝ)/8 ≤ 1-p := by linarith only [bias.1.2]
  have src : Balanced K (source k bias.1) (1/8) := bernoulli_balanced k _ _ a b
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := uniform_quantitative k pN pC
    (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  refine ⟨c,M,β,pc,pm,pb,?_⟩
  intro g d ctrl
  obtain ⟨_,windows,data⟩ := all g d ctrl
  have dim := exact_reading k bias.1 lin d.continuous.measurable (reaches k pN pC d ctrl)
  have sing := smooth_image k bias (g := g) (fun _ _ =>
    (d.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt)
  exact Projection.finish lin (image_conclusion d.continuous.measurable sing windows
    (data _ inferInstance src) (fun _ => dim))

theorem smooth_reading (k : Attractor K) (bias : Centered p)
    (lin : LinearInput (source k bias.1)) (d : ContDiff ℝ ∞ g)
    (nf : ∀ x ∈ K, NonflatAt g x) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ ReadingLaw K (source k bias.1) c M β g := by
  obtain ⟨N,C,pN,pC,ctrl⟩ := controlled k d nf
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := critical_controlled k bias lin pN pC
  exact ⟨c,M,β,pc,pm,pb,all g d ctrl⟩

theorem analytic_reading (k : Attractor K) (bias : Centered p)
    (lin : LinearInput (source k bias.1)) (h : AnalyticReading K g) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ ReadingLaw K (source k bias.1) c M β g := by
  obtain ⟨_,op,incl,ana,conn,nc⟩ := h
  obtain ⟨f,d,agree,nf⟩ := nonflat_extension k op incl ana conn nc
  obtain ⟨c,M,β,pc,pm,pb,law⟩ := smooth_reading k bias lin d nf
  have same : EqOn f g K := fun _ hx => (agree _ hx).eq_of_nhds
  exact ⟨c,M,β,pc,pm,pb,law_congr same ((source_full k bias.1).mono fun _ hx => same hx) law⟩

end Critical.Cantor.Jets
end
