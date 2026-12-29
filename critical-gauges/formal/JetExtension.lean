import JetAnalytic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Passage from an analytic germ on an open connected neighbourhood
of the attractor to a globally smooth representative. Values outside
the neighbourhood need not even be measurable. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree

variable {K U : Set Point} {g : Point → ℝ}

theorem extend_reading (k : Attractor K) (op : IsOpen U) (incl : K ⊆ U)
    (c : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  obtain ⟨u,s,d,r⟩ := op.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,ha,min⟩ := k.compact.exists_isMinOn k.ne d.continuous.continuousOn
  have pos : 0 < u a := by
    have nz : a ∈ Function.support u := s.symm ▸ incl ha
    exact lt_of_le_of_ne (r (mem_range_self a)).1 (Ne.symm nz)
  let bump := fun x => smoothTransition ((3/u a)*u x-1)
  have smooth : ContDiff ℝ ∞ bump :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul d).sub contDiff_const)
  let f := fun x => bump x * g x
  refine ⟨f,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases h : x ∈ U
    · exact smooth.contDiffAt.mul (c x h)
    have zero : u x = 0 := by
      by_contra ne
      exact h (s ▸ (show x ∈ Function.support u from ne))
    have z : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [d.continuous.continuousAt.eventually
        (gt_mem_nhds (show u x < u a/3 by rw [zero]; positivity))] with y hy
      have wy : 3/u a*u y-1 ≤ 0 := by
        rw [sub_nonpos,div_mul_eq_mul_div,div_le_iff₀ pos]
        linarith only [hy]
      simp only [f,bump,Real.smoothTransition.zero_of_nonpos wy,
        zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq z
  intro x hx
  have h : 2*u a/3 < u x := by linarith only [pos,show u a ≤ u x from min hx]
  filter_upwards [d.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
  have wy : 1 ≤ 3/u a*u y-1 := by
    rw [le_sub_iff_add_le,div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith only [hy]
  simp only [f,bump,Real.smoothTransition.one_of_one_le wy,one_mul]

theorem nonflat_extension (k : Attractor K) (op : IsOpen U) (incl : K ⊆ U)
    (h : AnalyticOnNhd ℝ g U) (connected : IsPreconnected U)
    (nc : ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b) :
    ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ K, f =ᶠ[𝓝 x] g) ∧
      ∀ x ∈ K, NonflatAt f x := by
  obtain ⟨f,d,agree⟩ := extend_reading k op incl (g := g) (fun x hx => (h x hx).contDiffAt)
  refine ⟨f,d,agree,?_⟩
  intro x hx
  obtain ⟨n,p,e⟩ := analytic_nonflat h connected nc (incl hx)
  exact ⟨n,p,by rw [((agree x hx).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]; exact e⟩

theorem analytic_direction (k : Attractor K) (op : IsOpen U) (incl : K ⊆ U)
    (h : AnalyticOnNhd ℝ g U) (connected : IsPreconnected U)
    (nc : ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b) :
    ∃ w, fderiv ℝ (g ∘ word w) 0 ex ≠ 0 := by
  obtain ⟨f,d,agree,nf⟩ := nonflat_extension k op incl h connected nc
  obtain ⟨w,b⟩ := successful_test d (nf _ k.start)
  have e : f ∘ word w =ᶠ[𝓝 0] g ∘ word w :=
    (agree _ (k.in_word w k.start)).comp_tendsto (word_cont w).continuousAt
  exact ⟨w,by rw [← e.fderiv_eq]; exact b⟩

end Critical.Cantor.Jets
end
