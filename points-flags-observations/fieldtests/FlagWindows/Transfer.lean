import FlagWindows.Rows

/-! # Moving a measurement between histories at sublinear total cost -/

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

section Prediction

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

variable {W : Type*} [MeasurableSpace W]
    {J : ℕ → Run Ω (FlagTiles.Label d) W} {K : ℕ → ℕ} {p : ℕ → Measure Ω}
    {g : ℕ → Ω → ℝ}

variable [Countable W] [MeasurableSingletonClass W]
    {N : ℕ → ℕ} {r : ℕ}

abbrev Schedule (d : ℕ) (Ω W : Type*) [MeasurableSpace Ω] [MeasurableSpace W]
    (N : ℕ → ℕ) := ∀ n, Fin (N n) → Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) W

variable {R : Schedule d Ω W N}

/-- The two absolute cells, together with the indicated prefix, have
a short list for the desired report on a measurable retained set.
The set is allowed to change with the accuracy. -/
structure Lists (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (R : Schedule d Ω W N) (β : ℝ) where
  keep : ℕ → ∀ n, Fin (N n) → Set Ω
  measurable : ∀ l n i, MeasurableSet (keep l n i)
  short : ∀ l n i, MeshCounts.On (keep l n i) (past v a T (R n i).start)
    (pair (R n i).coarse (R n i).fine) (R n i).report (accuracy l * Angular.block β n)

def Admissible (A' : Lists v a T R β) (x : Ω) (J : ℕ → Run Ω (FlagTiles.Label d) W)
    (K : ℕ → ℕ) := ∀ l : ℕ, ∀ᶠ n in atTop, ∀ j < K n,
      ∃ i, (J n).probe j = R n i ∧ x ∈ A'.keep l n i

omit [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [StandardBorelSpace Y]
    [Nonempty A] [Countable W] [MeasurableSingletonClass W] in
lemma Admissible.allowed {A' : Lists v a T R β} (ha : Admissible A' x J K) :
    ∀ᶠ n in atTop, (J n).allowed (R n) (K n) := by
  filter_upwards [ha 0] with n hn j hj
  obtain ⟨i,hi,_⟩ := hn j hj
  exact ⟨i,hi⟩

omit [Nonempty A] in
theorem predict (B : Record μ v T a) (A' : Lists v a T R β)
    (hr : ∀ᶠ n in atTop, N n+1 ≤ (n+2)^r) (hβ : 0 < β) :
    ∀ᵐ x ∂μ, ∀ (J : ℕ → Run Ω (FlagTiles.Label d) W) K, Admissible A' x J K →
      Covered J K (beliefs μ v (tape T a) x) x β := by
  let q (x : Ω) (z : Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) W) :=
    extra (belief μ v (tape T a) z.start x) (pair z.coarse z.fine) z.report x
  have h (l : ℕ) := MeshCounts.together (N := N) μ (fun n i t x ↦
    x ∈ A'.keep l n i → q x (R n i) ≤ accuracy l * Angular.block β n + t)
    (fun n i t ↦ by
      simp only [Classical.not_imp]
      exact (MeshCounts.bound μ (past_m B _) (A'.measurable l n i)
        (pair_m (R n i).base_m (R n i).fine_m) (R n i).label_m
        (A'.short l n i) t).trans (le_four _))
  filter_upwards [ae_all_iff.mpr h] with x hx J K ha ε he
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show 0 < ε/2 by positivity)
  change accuracy l < ε/2 at hl
  have ht := small (g := fun n ↦ priceAt n (N n)) hβ (negligible hβ hr)
    (by positivity : 0 < ε/2)
  filter_upwards [hx l,ha l,ht] with n hn hn' hh j hj
  obtain ⟨i,hi,hi'⟩ := hn' j hj
  change q x ((J n).probe j) ≤ _
  rw [hi]
  refine (hn i hi').trans ?_
  linarith only [hh,mul_le_mul_of_nonneg_right hl.le
    (Nat.cast_nonneg (α := ℝ) (Angular.block β n))]

end Prediction

section Transfer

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

variable {W : Type*} [MeasurableSpace W]
    {J : ℕ → Run Ω (FlagTiles.Label d) W} {K : ℕ → ℕ} {p : ℕ → Measure Ω}
    {g : ℕ → Ω → ℝ}

variable [Countable W] [MeasurableSingletonClass W]
    {N : ℕ → ℕ} {r : ℕ}

variable {R : Schedule d Ω W N}

variable {L : Form d (Y × A)}

def Sparse (J : ℕ → Run Ω (FlagTiles.Label d) W) (K : ℕ → ℕ) (β : ℝ) :=
  ∃ (m : ℕ) (C : ℝ), (∀ᶠ n in atTop, (J n).lag ≤ m) ∧ 0 ≤ C ∧
    ∀ᶠ n in atTop, (K n:ℝ) * Angular.block β n ≤ C*n

def Transfers (A' : Lists v a T R β) (p : ℕ → Measure Ω) (x : Ω)
    (F : Ω → Frame d) (w : ℕ → Block d) (D : ℝ) :=
  ∀ (J : ℕ → Run Ω (FlagTiles.Label d) W) K,
    Admissible A' x J K → Sparse J K β → Ordered J K → Uses J K F w D →
    Tendsto (fun n ↦ totalCost J K p x n / n) atTop (𝓝 0)

theorem transfer (B : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, FlagTrials.link L F v a T x)
    (he : StrictMono e) (hr : Drift μ L v a e)
    (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 < ρ)
    (A' : Lists v a T R β) (hN : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^r) :
    ∀ᵐ x ∂μ, Stable F T x (widths (plans B L) v a T x) D ρ β →
      Transfers A' (beliefs μ v (tape T a) x) x F (widths (plans B L) v a T x) D := by
  obtain ⟨g,hg,hu⟩ := one_step B ht hF h he hr D hβ hρ
  have hh := Angular.stationary μ B.observable (measurable_tape B.shift B.letter)
    hβ hN R ht hg.measurable hg.integrable
  have hp := predict B A' hN hβ
  have hl := (law B ht hF h he hr).frozen
  filter_upwards [hu,hh,hp,hl] with x hx hw hv hz hs J K ha h₀ ho hj
  obtain ⟨m,C,hm,hC,hk⟩ := h₀
  apply hw J K m C D (target μ v F a) ha.allowed hm hC hk hD
    (ends hj hD (end_rate hz))
  exact fun _ hδ ↦ rows hg (hx hs) hj ho (hv J K ha) hδ

end Transfer

end FlagWindows
end
