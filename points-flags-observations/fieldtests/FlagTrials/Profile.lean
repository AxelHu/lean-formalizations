import FlagTrials.Capacity
import FlagTrials.Return

/-! # The residual information profile at all prefixes -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise

section Comparison

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

omit [StandardBorelSpace Y] in
lemma comparison (hF : BorelFrame F) (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x))
    {t C : ℝ} {f : Ω → ℝ}
    (hc : 0 ≤ C) (hd : C*δ ≤ ε) (ht : t ≤ ε*n)
    (hs : Trends (fun j ↦ Orbit.score T (reading μ v (observe F) a) j x)
      (fun j ↦ Orbit.score T f j x) b 1 ε n)
    (hm : ∀ k ≤ n, (trial P hF s 0 k).miss v (observe F) a T x ≤ δ*n)
    (hp : ∀ j, (menuAt P hF s n j).valid μ v (observe F) a T f C t x) (hk : k ≤ n) :
    let L := surprise μ v a T x (report F s)
    b*k - 3*ε*n ≤ L 0 - L k ∧ L 0 - L k ≤ b*k + 2*ε*n := by
  have hl' : Traces (menuAt P hF s n) v (observe F) a T x 0 k (report F s) (δ*n) :=
    ⟨⟨k,Nat.lt_succ_of_le hk⟩,rfl,zero_add k,rfl,hm _ hk⟩
  have h₁ := hl'.lower hc hp
  have h₂ := (available (v := v) (a := a) (T := T) P hF s hk hl).upper hp
  have hk' : (k:ℝ) ≤ 1*n := by rw [one_mul];exact_mod_cast hk
  have hz (g : Ω → ℝ) : Orbit.score T g 0 x = 0 := by simp [Orbit.score]
  rw [hz] at h₁ h₂
  dsimp only
  constructor
  · linarith only [ht,h₁,hs.lower k hk',mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [ht,h₂,hs.upper k hk']

lemma profile {L : ℕ → ℝ} (hb : 0 ≤ b)
    (hn : 0 ≤ L n)
    (hr : ∃ k ≤ n, L k ≤ ε*n)
    (hg : ∀ k ≤ n, b*k - 3*ε*n ≤ L 0 - L k ∧ L 0 - L k ≤ b*k + 2*ε*n)
    (he : 0 < ε) (hk : k ≤ n) :
    |L k - b*(n-k:ℝ)| ≤ 6*ε*n := by
  obtain ⟨r,hr,hl⟩ := hr
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hr) hb
  have hu := (hg r hr).2
  have h₀ := (hg n le_rfl).1
  have hp := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)
  rw [abs_le]
  exact ⟨by linarith only [h₀,hn,hp,(hg k hk).2],
    by linarith only [hu,ht,hl,(hg k hk).1]⟩

end Comparison

section Whole

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

def Profile (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (F : Ω → Frame d) (x : Ω) (s : ℕ → Block d) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ n,
    |surprise μ v a T x (report F (s n)) k - b*(n-k:ℝ)| ≤ ε*n

/-- The same exceptional set works for every observed prefix,
including prefixes selected from the whole trajectory. -/
theorem whole (D : Record μ v T a) (E : Record μ (pair v (observe F)) T a)
    (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, connected P F v a T x)
    (hu : ∀ᵐ x ∂μ, approach (widths P v a T x) e) (he : StrictMono e) :
    ∀ᵐ x ∂μ, Profile μ v a T F x (nominal e) (Forecasts.info μ v (observe F) a).toReal := by
  have hi := finite D ht hF h hu he
  have h₀ := Forecasts.common D E hi ht (N := fun n ↦ n+1)
    (fun n ↦ menuAt P hF (nominal e n) n)
  have hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x) := h.mono fun _ hx ↦ lower_of hx
  filter_upwards [h₀,small_miss ht hF h hu he,last_return D ht hF h hu he]
    with x hx hm hr
  intro ε hε
  let η := ε/6
  have hη : 0 < η := by positivity
  obtain ⟨f,C,hC,hp⟩ := hx 1 η zero_le_one hη
  let δ := η/(C+1)
  have hd : 0 < δ := by positivity
  have hd' : C*δ ≤ η := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  filter_upwards [hp,hm δ hd,hr η hη,free_price hη] with n hn hn' hj hv k hk
  have hg (i) (hi' : i ≤ n) := comparison hF hl hC hd' hv hn.1 hn' hn.2 hi'
  have hL : 0 ≤ surprise μ v a T x (report F (nominal e n)) n :=
    zero_price _ _ _
  have hr' := profile (L := surprise μ v a T x (report F (nominal e n)))
    (b := (Forecasts.info μ v (observe F) a).toReal) ENNReal.toReal_nonneg hL hj hg hη hk
  rw [show 6*η = ε by unfold η;ring] at hr'
  exact hr'

end Whole

end FlagTrials
end
