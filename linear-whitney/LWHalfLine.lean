import LWContinuation

/-!
Recovery from the negative half-line. No additivity of the recovery is used to
construct a linear right inverse.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Recovery

open Real

/-- Data for the negative half-line. Neither linearity nor homogeneity
nor continuity is required in this definition. -/
structure Recovery (w : Weight) where
  T : (ℝ → ℝ) → ℕ → ℝ → ℝ
  tower : ∀ f, Core (fun _ => w) f → Tower (T f) 1
  keeps : ∀ f, Core (fun _ => w) f → ∀ j, jet f j ≤ T f j 0
  same : ∀ f g, Core (fun _ => w) f → Core (fun _ => w) g →
    EqOn f g (Iic 0) → T f = T g

namespace Recovery
variable {w : Weight} (q : Recovery w)

def test (b a B : ℝ) : Prop :=
  0 < b ∧ 0 < a ∧ 0 < B ∧ ∀ f, Core (fun _ => w) f → ∀ C : ℝ,
    0 < C → LineBound w f b C → Bounds w (q.T f) 1 (B*C) a

def forward := ∀ b, 0 < b → ∃ a B, q.test b a B
def backward := ∀ a, 0 < a → ∃ b B, q.test b a B

/-- All steps act on a single family, even though the witnesses used
to estimate the input can depend on the step. -/
theorem probes :
    ∃ g : Exponentials, ∀ b a B, q.test (33*b) a B → g.estimate w b a B := by
  have ht (ξ : ℝ) (hξ : 0 < ξ) :=
    Exponentials.supply (fun _ => w) w hξ zero_lt_one
  choose! f hf hj hv _ using ht
  let g : Exponentials :=
    ⟨fun ξ => q.T (f ξ),fun ξ hξ => q.tower _ (hf ξ hξ),
      fun ξ hξ j => (hj ξ hξ j).symm.le.trans (q.keeps _ (hf ξ hξ) j)⟩
  refine ⟨g,?_⟩
  rintro b a B ⟨hb,ha,hB,hh⟩
  have hbp : 0 < b := by linarith
  refine ⟨hbp,ha,hB,?_⟩
  intro ξ hξ
  obtain ⟨u,hu,_,he,hc⟩ := Exponentials.supply (fun _ => w) w hξ hbp
  have heq : g.F ξ = q.T u :=
    q.same _ _ (hf ξ hξ) hu fun x hx => (hv ξ hξ x hx).trans (he x hx).symm
  rw [heq]
  exact hh _ hu _ (exp_pos _) hc

variable {q}

theorem forward.criterion (h : q.forward) : R w.M w := by
  obtain ⟨g,hg⟩ := q.probes
  apply Exponentials.forward.criterion (g := g)
  intro b hb
  obtain ⟨a,B,ht⟩ := h (33*b) (by positivity)
  exact ⟨a,B,hg b a B ht⟩

theorem backward.strong (h : q.backward) : Strong w := by
  obtain ⟨g,hg⟩ := q.probes
  apply Exponentials.backward.strong (g := g)
  intro a ha
  obtain ⟨b,B,ht⟩ := h a ha
  exact ⟨b/33,B,hg _ a B (by rw [show 33*(b/33)=b by ring]; exact ht)⟩

end Recovery

end Recovery

section HalfReturn

open scoped ContDiff

lemma half_jet {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn f g (Iic 0)) : jet f = jet g := by
  funext j
  have h : EqOn (iteratedDeriv j f) (iteratedDeriv j g) (Iio 0) := by
    intro x hx
    have hh : f =ᶠ[𝓝 x] g := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact he (show y ≤ 0 from le_of_lt hy)
    exact hh.iteratedDeriv_eq j
  have hc (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) : Continuous (iteratedDeriv j u) :=
    continuous_iff_continuousAt.mpr fun x => (smooth_derivative hu j x).continuousAt
  exact h.closure (hc f hf) (hc g hg) (show (0:ℝ) ∈ closure (Iio 0) by simp)

variable {w : Weight} {S : Submodule ℝ (ℕ → ℝ)} {E : S →ₗ[ℝ] (ℝ → ℝ)} {L C h : ℝ}

/-- Restrict one genuine linear operator to negative half-line tests. -/
theorem Step.half (hL : 0 < L) (hs : Step w.M w E L C h) :
    ∃ q : Recovery w, ∀ {b a D}, 0 < b → 0 < a → 0 < D →
      Step w.M w E b D a → q.test b a D := by
  classical
  let U (v : ℕ → ℝ) := if hv : v ∈ S then E ⟨v,hv⟩ else 0
  have he (f : ℝ → ℝ) (hf : Core (fun _ => w) f) : Realizes (jet f) (U (jet f)) := by
    obtain ⟨B,hB,hw⟩ := hf.2 0 1 L zero_lt_one hL
    obtain ⟨ha,hu,_⟩ := hs _ _ hB (window_origin zero_lt_one hw)
    unfold U
    rw [dif_pos ha]
    exact hu
  let q : Recovery w := {
    T := fun f j => iteratedDeriv j (U (jet f))
    tower := fun f hf j x _ => smooth_derivative (he f hf).1 j x
    keeps := fun f hf j => ((he f hf).2 j).symm.le
    same := fun f g hf hg hfg => by rw [half_jet hf.1 hg.1 hfg] }
  refine ⟨q,?_⟩
  intro b a D hb ha hD ht
  refine ⟨hb,ha,hD,?_⟩
  intro f _ F hF hf j x _
  have hj : JetBound w.M (jet f) b F := fun i => hf i 0
  obtain ⟨hi,_,hh⟩ := ht _ _ hF hj
  change |iteratedDeriv j (U (jet f)) x| ≤ _
  unfold U
  rw [dif_pos hi]
  exact hh j x

theorem RightR.recovery (h : RightR w.M w) :
    ∃ q : Recovery w, q.forward := by
  obtain ⟨S,E,hh⟩ := h
  obtain ⟨_,_,_,_,hs⟩ := hh 1 zero_lt_one
  obtain ⟨q,hq⟩ := hs.half zero_lt_one
  refine ⟨q,?_⟩
  intro b hb
  obtain ⟨a,D,ha,hD,ht⟩ := hh b hb
  exact ⟨a,D,hq hb (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hD) ht⟩

theorem RightB.recovery (h : RightB w.M w) :
    ∃ q : Recovery w, q.backward := by
  obtain ⟨S,E,hh⟩ := h
  obtain ⟨_,_,hL,_,hs⟩ := hh 1 zero_lt_one
  obtain ⟨q,hq⟩ := hs.half hL
  refine ⟨q,?_⟩
  intro a ha
  obtain ⟨b,D,hb,hD,ht⟩ := hh a ha
  exact ⟨b,D,hq hb ha (zero_lt_one.trans_le hD) ht⟩

end HalfReturn

section NegativeSide

/-- A single negative half-line recovery, even if nonlinear and only
majorizing the jets, already forces a real linear right inverse for
all jets on the whole line. -/
theorem negative_roumieu (w : Weight) :
    ((∃ q : Recovery w, q.forward) ↔ R w.M w) ∧
      (R w.M w ↔ RightR w.M w) ∧
      ((∃ g : Exponentials, g.forward w) ↔ R w.M w) := by
  have h := (roumieu_criterion w.M_pos w.M_zero (w := w)).1
  have hr : R w.M w → ∃ q : Recovery w, q.forward := fun hR => (h.mp hR).recovery
  refine ⟨⟨?_,hr⟩,h,⟨?_,?_⟩⟩
  · rintro ⟨q,hq⟩
    exact hq.criterion
  · rintro ⟨g,hg⟩
    exact hg.criterion
  · intro hR
    obtain ⟨q,hq⟩ := hr hR
    obtain ⟨g,hg⟩ := q.probes
    refine ⟨g,?_⟩
    intro b hb
    obtain ⟨a,B,ht⟩ := hq (33*b) (by positivity)
    exact ⟨a,B,hg b a B ht⟩

/-- With the reversed order of estimates the exact obstruction is
strong non-quasianalyticity. -/
theorem negative_beurling (w : Weight) :
    ((∃ q : Recovery w, q.backward) ↔ Strong w) ∧
      (Strong w ↔ RightB w.M w) ∧
      ((∃ g : Exponentials, g.backward w) ↔ Strong w) := by
  have hr : Strong w → RightB w.M w :=
    fun hs => hs.criterion.operator w.M_pos w.M_zero
  have he : (∃ q : Recovery w, q.backward) ↔ Strong w :=
    ⟨by rintro ⟨q,hq⟩;exact hq.strong,fun hs => (hr hs).recovery⟩
  refine ⟨he,⟨hr,fun h => he.mp h.recovery⟩,⟨?_,?_⟩⟩
  · rintro ⟨g,hg⟩
    exact hg.strong
  · intro hs
    obtain ⟨q,hq⟩ := he.mpr hs
    obtain ⟨g,hg⟩ := q.probes
    refine ⟨g,?_⟩
    intro a ha
    obtain ⟨b,B,ht⟩ := hq a ha
    exact ⟨b/33,B,hg _ a B (by rw [show 33*(b/33)=b by ring];exact ht)⟩

end NegativeSide

end MixedWhitney.Linear
