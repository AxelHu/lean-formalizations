import JumpOperator
import Mathlib.Analysis.Convex.Continuous

/-! The finite-jump second-moment operator preserves the cone of
bounded, continuous, decreasing convex functions of squared radius.
The proof works on arbitrary finite supports without an optimizer
or compactness assumption on the space of jump laws. -/

noncomputable section
namespace FlagRecovery.Hinge
open Set Filter Topology

def radial (g : ℝ → ℝ) (V t : ℝ) := K g V (Real.sqrt t)

variable {g : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V) (decr : AntitoneOn g (Ici 0))
include hV decr

theorem clamp {s : ℝ} (hs : 0 ≤ s) : g s ≤ radial g V s ∧ radial g V s ≤ g 0 := by
  have a := feasible decr (available hV g (Real.sqrt s))
  rw [sq,Real.sq_sqrt hs] at a
  exact ⟨a,least hV fun _ h => returns_bound decr h⟩

theorem radial_decr : AntitoneOn (radial g V) (Ici 0) := by
  intro x _ y _ h
  exact contract decr hV (Real.sqrt_nonneg x) (Real.sqrt_le_sqrt h)

omit hV in
theorem to_endpoint {s m b : ℝ} (hs : 0 ≤ s) (eq : radial g V s = m*s+b) :
    Endpoint g V m b (Real.sqrt s) := by
  intro S p law mean cap
  rw [Real.sq_sqrt hs,← eq]
  exact feasible decr ⟨_,_,law,mean,cap,rfl⟩

variable (conv : ConvexOn ℝ (Ici 0) g) (cont : ContinuousOn g (Ici 0))
include conv cont

theorem convex : ConvexOn ℝ (Ici 0) (radial g V) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro l x r hl hr lx xr
  have left := mem_Ici.mp hl
  have right := mem_Ici.mp hr
  have mid := left.trans lx.le
  have lr := lx.trans xr
  let m := (radial g V r - radial g V l)/(r-l)
  let b := radial g V l-m*l
  have hm : m ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (radial_decr hV decr hl hr lr.le)) (sub_nonneg.mpr lr.le)
  have eq : m*(r-l) = radial g V r - radial g V l := div_mul_cancel₀ _ (sub_pos.mpr lr).ne'
  have al : radial g V l = m*l+b := by unfold b; ring
  have ar : radial g V r = m*r+b := by linarith only [eq,al]
  have ax : radial g V x ≤ m*x+b := by
    apply least hV
    rintro _ ⟨S,p,law,mean,cap,rfl⟩
    have t := chord_limit decr conv cont (Real.sqrt_nonneg l) hm
      (to_endpoint decr left al) (to_endpoint decr right ar)
      S p law ((Real.sqrt_le_sqrt lx.le).trans_eq mean.symm)
      (mean.le.trans (Real.sqrt_le_sqrt xr.le)) cap
    rw [mean,Real.sq_sqrt mid] at t
    exact t
  apply le_trans (b := m)
  · rw [div_le_iff₀ (sub_pos.mpr lx)]
    linarith only [ax,al]
  rw [le_div_iff₀ (sub_pos.mpr xr)]
  linarith only [ax,ar]

theorem continuous : ContinuousOn (radial g V) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl|pos
  · have u := (clamp hV decr (s := 0) le_rfl)
    have eq := le_antisymm u.2 u.1
    rw [ContinuousWithinAt,eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (cont _ ht) tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (clamp hV decr hx).1
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (clamp hV decr hx).2
  have c := (convex hV decr conv cont).continuousOn_interior
  rw [interior_Ici] at c
  exact (c.continuousAt (Ioi_mem_nhds pos)).continuousWithinAt

/-- All properties for the next iteration. Both bounds are unchanged. -/
theorem preserves {a b : ℝ} (bounded : ∀ t, 0 ≤ t → a ≤ g t ∧ g t ≤ b) :
    (∀ x, K g V x = radial g V (x^2)) ∧
    (∀ t, 0 ≤ t → a ≤ radial g V t ∧ radial g V t ≤ b) ∧
    AntitoneOn (radial g V) (Ici 0) ∧ ConvexOn ℝ (Ici 0) (radial g V) ∧
    ContinuousOn (radial g V) (Ici 0) := by
  refine ⟨?_,?_,radial_decr hV decr,convex hV decr conv cont,continuous hV decr conv cont⟩
  · intro x
    rw [radial,Real.sqrt_sq_eq_abs]
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]
    rw [abs_of_nonpos p,even decr hV]
  intro t ht
  exact ⟨(bounded t ht).1.trans (clamp hV decr ht).1,
    (clamp hV decr ht).2.trans (bounded _ le_rfl).2⟩

end FlagRecovery.Hinge
