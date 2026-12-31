import FlagWindows.Matching

/-! # The absolute error with sample-dependent resolutions -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagWindows
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Across

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β C h : ℝ} {f : Ω → ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

variable {J : ℕ → ChainOfMeshes d Ω} {K : ℕ → ℕ}
    {L : Form d (Y × A)} {p : ℕ → Measure Ω}

omit [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A] in
lemma admissible (v : Ω → Y) (a : Ω → A) (hF : BorelFrame F)
    {B : Set Ω} (hm : MeasurableSet B) (hl : ∀ x ∈ B, CutRecovery.Lower (F x))
    (hb : x ∈ B) (hβ : 0 < β) (hρ : 0 < ρ)
    (hs : Stable F T x w D ρ β) (hw : approach w e)
    (hu : Uses J K F w D) (hq : Earlier J K F w) :
    Admissible (offers v a T hF hm hl β) x J K := by
  intro l
  obtain ⟨η,hη,hc⟩ := paid d hβ (accuracy_pos l)
  filter_upwards [hu,hq,eventually_short hw,early_enough D,hs η hη,hc] with
    n hn hn' hz hd ht he j hj
  obtain ⟨hm',hm₀⟩ := hn j (by omega)
  obtain ⟨hf,hf₀⟩ := hn (j+(J n).lag) (by omega)
  obtain ⟨k,hk,hk₀⟩ := hn' j hj
  obtain ⟨i,hi,hh⟩ := fits hF ((J n).probe j) hz (hd _ hm') (hd _ hf) hk
    hm₀ hf₀ hk₀ hρ.le (ht _ hf).2 he
  exact ⟨i,hi,by simpa only [offers,if_pos hh] using hb⟩

def Across (p : ℕ → Measure Ω) (x : Ω) (F : Ω → Frame d)
    (w : ℕ → Block d) (D β : ℝ) :=
  ∀ (J : ℕ → ChainOfMeshes d Ω) K, Sparse J K β → Ordered J K →
      Uses J K F w D → Earlier J K F w →
    Tendsto (fun n ↦ totalCost J K p x n / n) atTop (𝓝 0)

/-- Any coarser absolute mesh can serve as the report. The clock,
the lag, and the intermediate resolutions can all depend on the path. -/
theorem across (B : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, FlagTrials.link L F v a T x)
    (he : StrictMono e) (hr : Drift μ L v a e)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∀ᵐ x ∂μ, Stable F T x (widths (plans B L) v a T x) D ρ β →
      Across (beliefs μ v (tape T a) x) x F (widths (plans B L) v a T x) D β := by
  obtain ⟨hc,hw⟩ := prefixes B ht h hr
  obtain ⟨E,hm,hb,hl⟩ := full_part (hc.mono fun _ hx ↦ lower_of hx)
  have hg := transfer B ht hF h he hr hD hβ hρ
    (offers v a T hF hm hl β) (Eventually.of_forall (triple_poly d))
  filter_upwards [hb,hw,hg] with x hx hy hz hs J K hk ho hu hq
  exact hz hs J K (admissible v a hF hm hl hx hβ hρ hs hy hu hq) hk ho hu

end Across

section Absolute

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β C h : ℝ} {f : Ω → ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

variable {J : ℕ → ChainOfMeshes d Ω} {K : ℕ → ℕ}
    {L : Form d (Y × A)} {p : ℕ → Measure Ω}

def endpoints (hF : BorelFrame F) (w : ℕ → Block d) (τ : ℕ → ℕ) (l : ℕ) :
    ChainOfMeshes d Ω where
  lag := l
  time := τ
  start _ := 0
  le _ := Nat.zero_le _
  mesh j := cells F w (τ j)
  read j := cells F w (τ (j+l))
  hm _ := report_m hF _
  hr _ := report_m hF _

open Finset

def Vanishes (p : ℕ → Measure Ω) (x : Ω) (F : Ω → Frame d)
    (w : ℕ → Block d) (D β : ℝ) :=
  ∀ (τ : ℕ → ℕ → ℕ) (l K : ℕ → ℕ) (m : ℕ) (C : ℝ),
    (∀ᶠ n in atTop, l n ≤ m) → 0 ≤ C →
    (∀ᶠ n in atTop, (K n:ℝ) * Angular.block β n ≤ C*n) →
    (∀ᶠ n in atTop, ∀ j < K n + l n, (τ n j:ℝ) ≤ D*n) →
    (∀ᶠ n in atTop, ∀ j < K n, τ n j ≤ τ n (j+l n)) →
    Tendsto (fun n ↦ (∑ j ∈ range (K n), |defect (p 0) (p (τ n j))
      (cells F w (τ n j)) (cells F w (τ n (j+l n))) x|) / n) atTop (𝓝 0)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Across.absolute (hp : Across p x F w D β) (hF : BorelFrame F) :
    Vanishes p x F w D β := by
  intro τ l K m C hl hC hk ht ho
  let Z := fun n ↦ endpoints hF w (τ n) (l n)
  have hu : Uses Z K F w D := ht.mono fun _ hh j hj ↦ ⟨hh j hj,rfl⟩
  have he : Earlier Z K F w :=
    Eventually.of_forall fun n j _ ↦ ⟨τ n (j+l n),le_rfl,rfl⟩
  exact (Angular.separate (hp Z K ⟨m,C,hl,hC,hk⟩ ho hu he)).1

theorem absolute (B : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, FlagTrials.link L F v a T x)
    (he : StrictMono e) (hr : Drift μ L v a e)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∀ᵐ x ∂μ, Stable F T x (widths (plans B L) v a T x) D ρ β →
      Vanishes (beliefs μ v (tape T a) x) x F (widths (plans B L) v a T x) D β :=
  (across B ht hF h he hr hD hβ hρ).mono fun _ hx hs ↦ (hx hs).absolute hF

end Absolute

end FlagWindows
end
