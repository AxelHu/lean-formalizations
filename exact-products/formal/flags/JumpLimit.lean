import JumpChord
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! One-sided continuity suffices. Shifting in the squared
radius removes any finite derivative assumption at the origin. -/

noncomputable section
namespace FlagRecovery.Hinge
open Set Filter Topology

variable {g : ℝ → ℝ}

theorem interior_support (decr : AntitoneOn g (Ici 0))
    (conv : ConvexOn ℝ (Ici 0) g) {x : ℝ} (hx : 0 < x) :
    ∃ a b, a ≤ 0 ∧ g x = a*x+b ∧ ∀ u, 0 ≤ u → a*u+b ≤ g u := by
  let slopes := {t : ℝ | ∃ r, 0 ≤ r ∧ r < x ∧ t = (g x-g r)/(x-r)}
  have mem : slopes.Nonempty := ⟨_,0,le_rfl,hx,rfl⟩
  have bound : ∀ t ∈ slopes, t ≤ 0 := by
    rintro _ ⟨r,hr,low,rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (decr hr hx.le low.le))
      (sub_nonneg.mpr low.le)
  refine ⟨sSup slopes,g x-sSup slopes*x,csSup_le mem bound,by ring,?_⟩
  intro t ht
  rcases lt_trichotomy t x with h|rfl|h
  · have z := le_csSup (s := slopes) ⟨0,bound⟩
      (show (g x-g t)/(x-t) ∈ slopes from ⟨_,ht,h,rfl⟩)
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp z]
  · exact (show sSup slopes*t+(g t-sSup slopes*t) = g t by ring).le
  have z : sSup slopes ≤ (g t-g x)/(t-x) := by
    apply csSup_le mem
    rintro _ ⟨r,hr,low,rfl⟩
    exact conv.slope_mono_adjacent hr ht low h
  linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp z]

theorem shift_support (decr : AntitoneOn g (Ici 0))
    (conv : ConvexOn ℝ (Ici 0) g) {e : ℝ} (he : 0 < e) :
    Supported (fun u => g (u+e)) := by
  intro x hx
  obtain ⟨a,b,neg,eq,bound⟩ := interior_support decr conv (add_pos_of_nonneg_of_pos hx he)
  refine ⟨a,a*e+b,neg,?_,?_⟩
  · linarith only [eq]
  intro t ht
  linarith only [bound _ (add_nonneg ht he.le)]

theorem payoff_limit (cont : ContinuousOn g (Ici 0)) (S : Finset ℝ) (p : ℝ → ℝ) :
    Tendsto (fun e => payoff S p (fun u => g (u+e))) (𝓝[>] 0) (𝓝 (payoff S p g)) := by
  unfold payoff avg
  refine tendsto_finset_sum (f := fun y e => p y * g (sq y+e)) S ?_
  intro y _
  have t : Tendsto (fun e : ℝ => sq y+e) (𝓝[>] 0) (𝓝[Ici 0] (sq y)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have d : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using d.const_add (sq y)
    filter_upwards [self_mem_nhdsWithin] with e he
    exact add_nonneg (sq_nonneg y) (le_of_lt he)
  exact ((cont _ (sq_nonneg y)).tendsto.comp t).const_mul _

variable {V m c l r : ℝ}

theorem shifted (decr : AntitoneOn g (Ici 0)) (endpt : Endpoint g V m c l)
    {e : ℝ} (he : 0 < e) : Endpoint (fun u => g (u+e)) V m c l := by
  intro S p law eq cap
  exact (law.mono (f := fun y => g (sq y+e)) (g := fun y => g (sq y))
    fun y _ => decr (sq_nonneg y) (add_nonneg (sq_nonneg y) he.le)
      (le_add_of_nonneg_right he.le)).trans (endpt _ _ law eq cap)

theorem chord_limit (decr : AntitoneOn g (Ici 0)) (conv : ConvexOn ℝ (Ici 0) g)
    (cont : ContinuousOn g (Ici 0)) (hl : 0 ≤ l) (hm : m ≤ 0)
    (left : Endpoint g V m c l) (right : Endpoint g V m c r)
    (S : Finset ℝ) (p : ℝ → ℝ) (law : Law S p) (low : l ≤ avg S p id)
    (high : avg S p id ≤ r) (small : spread S p ≤ V) :
    payoff S p g ≤ m*(avg S p id)^2+c := by
  apply le_of_tendsto (payoff_limit cont S p)
  filter_upwards [self_mem_nhdsWithin] with e he
  exact chord hl hm (shifted decr left he) (shifted decr right he)
    (shift_support decr conv he) _ _ law low high small

end FlagRecovery.Hinge
