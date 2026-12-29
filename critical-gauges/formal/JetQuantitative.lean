import JetExtension
import JetBuffer
import JetWindows
import ProjectionBridge

/-! The quantitative conclusions for every smooth reading in one
controlled family, and invariance under changing the representative
outside K. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree Critical.Fine Projection

variable {K : Set Point} {g f : Point → ℝ} {N : ℕ} {a C β c : ℝ}
  {μ : Measure Point} [IsProbabilityMeasure μ]

def Quantitative (K : Set Point) (g : Point → ℝ) (a c C β : ℝ) :=
  0 < diam (g '' K) ∧ Intervals (g '' K) c ∧
    ∀ μ : Measure Point, IsProbabilityMeasure μ → Balanced K μ a →
      (μ.map g).support = g '' K ∧ Estimate K μ g C β

theorem uniform_quantitative (k : Attractor K) (pN : 0 < N) (pC : 0 ≤ C)
    (pa : 0 < a) (au : a < 1) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
      ∀ g, ContDiff ℝ ∞ g → Controlled N C g → Quantitative K g a c M β := by
  obtain ⟨J,δ,pJ,pd,du,tests⟩ := Jets.families k pN pC
  obtain ⟨M,β,pm,pb,all⟩ := Tree.common k pJ pd du pa au
  refine ⟨2*δ,M,β,by positivity,pm,pb,?_⟩
  intro g smooth ctrl
  have cond := tests g smooth ctrl
  have big := positive_diameter k smooth (reaches k pN pC smooth ctrl)
  refine ⟨big,intervals k cond smooth pd,?_⟩
  intro ν prob src
  exact ⟨exact_support k src pa smooth.continuous,all ν prob src g smooth.continuous big cond⟩

theorem on_source (k : Attractor K) (src : Balanced K μ a) (e : EqOn f g K) :
    f =ᵐ[μ] g := by
  have h : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr (Tree.full k src)
  exact h.mono fun _ hx => e hx

theorem estimate_congr (e : EqOn f g K) (agree : f =ᵐ[μ] g)
    (est : Estimate K μ f C β) : Estimate K μ g C β := by
  have im : f '' K = g '' K := e.image_eq
  refine ⟨?_,?_⟩
  · intro ε p small
    refine le_trans (b := μ.real (band K f (ε*diam (f '' K))))
      (real_mono ?_) (est.1 ε p small)
    filter_upwards [agree] with x hx
    simp [band,im,hx]
  filter_upwards [agree,est.2] with x hx h
  rwa [hx,im] at h

theorem Quantitative.congr (h : Quantitative K f a c C β) (k : Attractor K)
    (e : EqOn f g K) : Quantitative K g a c C β := by
  have im : f '' K = g '' K := e.image_eq
  refine ⟨im ▸ h.1,im ▸ h.2.1,?_⟩
  intro ν prob src
  have agree := on_source k src e
  obtain ⟨support,est⟩ := h.2.2 ν prob src
  rw [← Measure.map_congr agree]
  exact ⟨support.trans im,estimate_congr e agree est⟩

theorem law_congr (e : EqOn f g K) (agree : f =ᵐ[μ] g)
    (law : ReadingLaw K μ c C β f) : ReadingLaw K μ c C β g := by
  obtain ⟨dim,sing,supp,inside,window,est⟩ := law
  have im : f '' K = g '' K := e.image_eq
  unfold ReadingLaw
  rw [← Measure.map_congr agree]
  exact ⟨dim,sing,supp.trans im,inside,im ▸ window,estimate_congr e agree est⟩

end Critical.Cantor.Jets
end
