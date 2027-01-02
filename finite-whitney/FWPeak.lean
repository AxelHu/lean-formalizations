import FWDepth
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Set Filter Topology

lemma left_peak {f : ℝ → ℝ} {v t c : ℝ} (ht : 0 < t)
    (hd : HasDerivAt f v t)
    (hm : ∀ r ∈ Icc 0 t, |f r| - c*r ≤ |f t| - c*t) : c ≤ |v| := by
  have h := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE t)).abs
  apply ge_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  rw [slope_def_field,abs_div,abs_of_neg (sub_neg.mpr hr.2)]
  apply (le_div_iff₀ (by linarith [hr.2])).mpr
  rw [abs_sub_comm]
  linarith [hm r ⟨hr.1.le,hr.2.le⟩,abs_sub_abs_le_abs_sub (f t) (f r)]

/-- A family may grow fastest away from a norming point. A single
translation realizes a large relative derivative at a norming point,
also when that translation is the right endpoint of the time interval. -/
theorem peak_shift {X : Type*} [TopologicalSpace X] {A : Set X}
    (hc : IsCompact A) {s : ℝ} (hs : 0 < s) (f v : X → ℝ → ℝ)
    (hf : Continuous (fun q : X × ℝ => f q.1 q.2))
    (hd : ∀ x ∈ A, ∀ t ∈ Icc 0 s, HasDerivAt (f x) (v x t) t)
    (h₀ : ∀ x ∈ A, |f x 0| ≤ 1)
    (he : ∃ a ∈ A, ∃ u ∈ Icc 0 s, 3 ≤ |f a u|) :
    ∃ x ∈ A, ∃ t ∈ Ioc 0 s, 1 < |f x t| ∧
      (∀ y ∈ A, |f y t| ≤ |f x t|) ∧ |f x t| ≤ 2*s*|v x t| := by
  obtain ⟨a,ha,u,hu,hau⟩ := he
  have hn : (A ×ˢ Icc 0 s).Nonempty := ⟨(a,u),ha,hu⟩
  have hk := hc.prod (isCompact_Icc (a := (0:ℝ)) (b := s))
  obtain ⟨⟨b,w⟩,⟨hb,hw⟩,hmax⟩ := hk.exists_isMaxOn hn hf.abs.continuousOn
  have hb' : 3 ≤ |f b w| := hau.trans (hmax (a := (a,u)) ⟨ha,hu⟩)
  let c := |f b w| / (2*s)
  have hc' : 0 ≤ c := by unfold c; positivity
  have heq : c * (2*s) = |f b w| := div_mul_cancel₀ _ (by positivity)
  have hcont := hf.abs.sub ((continuous_const (y := c)).mul continuous_snd)
  obtain ⟨⟨x,t⟩,⟨hx,ht⟩,hm⟩ := hk.exists_isMaxOn hn hcont.continuousOn
  have hcmp (y : X) (hy : y ∈ A) (r : ℝ) (hr : r ∈ Icc 0 s) :
      |f y r| - c*r ≤ |f x t| - c*t := hm (a := (y,r)) ⟨hy,hr⟩
  have hpeak : 1 < |f x t| - c*t := by
    have hws := mul_le_mul_of_nonneg_left hw.2 hc'
    linarith [hcmp b hb w hw]
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by
    intro ht₀
    subst t
    linarith [h₀ x hx])
  have hl := left_peak ht' (hd x hx t ht) (fun r hr =>
    hcmp x hx r ⟨hr.1,hr.2.trans ht.2⟩)
  refine ⟨x,hx,t,⟨ht',ht.2⟩,?_,?_,?_⟩
  · linarith [mul_nonneg hc' ht'.le]
  · intro y hy
    linarith [hcmp y hy t ht]
  · have hup : |f x t| ≤ |f b w| := hmax (a := (x,t)) ⟨hx,ht⟩
    rw [← heq,mul_comm] at hup
    exact hup.trans (mul_le_mul_of_nonneg_left hl (by positivity))

end FiniteWhitney
