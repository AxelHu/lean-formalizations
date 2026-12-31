import FlagWindows.Budget
import FlagWindows.Tests

/-! # One family of tests for all short windows -/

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

section Fine

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {U : Type*} {Q : ℕ → Ω → U} {p : ℕ → Measure Ω}
    {S L : ℕ → ℝ}

def value (p : ℕ → Measure Ω) (x : Ω) (Q : ℕ → Ω → U) (j t : ℕ) :=
  loss (p j) (Q t) x

/-- S is the lower test sum. L is the log likelihood sum. -/
structure Controlled (p : ℕ → Measure Ω) (x : Ω) (Q : ℕ → Ω → U)
    (S L : ℕ → ℝ) (H m : ℝ) : Prop where
  last : ∀ t : ℕ, (t:ℝ) ≤ H → value p x Q t t ≤ m
  coarse : ∀ j t u : ℕ, (j:ℝ) ≤ H → t ≤ u → (u:ℝ) ≤ H →
    extra (p j) (Q u) (Q t) x ≤ m
  both : ∀ i k t : ℕ, i ≤ k → k ≤ t → (t:ℝ) ≤ H →
    S k - S i - m ≤ value p x Q i t - value p x Q k t ∧
    value p x Q i t - value p x Q k t ≤ L k - L i + m
  pos : ∀ i t u, seen (p i) (pair (Q t) (Q u)) x

theorem Controlled.fine [∀ j, IsProbabilityMeasure (p j)]
    (h : Controlled p x Q S L H m) (ht : t ≤ u) (hu : (u:ℝ) ≤ H) :
    S u - S t - 2*m ≤ extra (p t) (Q t) (Q u) x ∧
      extra (p t) (Q t) (Q u) x ≤ L u - L t + 3*m := by
  have h₀ := (Nat.cast_le.mpr ht).trans hu
  have hn : 0 ≤ value p x Q u u := zero_price _ _ _
  have hm : 0 ≤ value p x Q t t := zero_price _ _ _
  have h₁ := h.last t h₀
  have h₂ := h.last u hu
  have h₃ := h.both t u u ht le_rfl hu
  have h₄ := h.coarse t t u h₀ ht hu
  have h₅ : value p x Q t u - value p x Q t t ≤ extra (p t) (Q t) (Q u) x :=
    extra_low (h.pos t t u)
  have he : extra (p t) (Q t) (Q u) x + value p x Q t t =
      extra (p t) (Q u) (Q t) x + value p x Q t u := by
    rw [extra,extra,value,value,sub_add_cancel,sub_add_cancel,flip_loss]
  exact ⟨by linarith only [hn,h₁,h₃.1,h₅],by linarith only [hm,h₂,h₃.2,h₄,he]⟩

def cells (F : Ω → Frame d) (w : ℕ → Block d) (t : ℕ) := cellAt F (w t)

end Fine

section Control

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

theorem on_paths (B : Record μ v T a) (hF : BorelFrame F)
    (hc : ∀ᵐ x ∂μ, connected P F v a T x)
    (hw : ∀ᵐ x ∂μ, approach (widths P v a T x) e)
    (hβ : 0 < β) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hp : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, Holds hF P μ v a T x f C D n)
    (he : 0 < ε) :
    ∀ᵐ x ∂μ, Stable F T x (widths P v a T x) D ρ β →
      ∀ᶠ n : ℕ in atTop,
        Controlled (beliefs μ v (tape T a) x) x (cells F (widths P v a T x))
          (fun i ↦ Orbit.score T f i x)
          (fun i ↦ Orbit.score T (reading μ v (observe F) a) i x)
          (D*n) (ε * Angular.block β n) := by
  have hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x) := hc.mono fun _ hx ↦ lower_of hx
  obtain ⟨η,hη,ha⟩ := affordable d hβ hρ hC he
  let cost := fun n ↦ η * Angular.block β n
  filter_upwards [hc,hp,all_ends B hF hc hw D cost,all_coarse B hF hl hw D cost hρ.le,
    all_positive B hF] with x hx h₀ h₁ h₂ hz
  intro hs
  filter_upwards [h₀,h₁,h₂,ha,hs η hη] with n hn ht hu hv hg
  refine ⟨fun t h ↦ (ht _ h (hg _ h).1).trans hv.last,?_,?_,fun i t u ↦ hz i _ _⟩
  · intro i t u hi h h'
    exact (hu _ _ _ hi h h' (hg _ h').2).trans hv.compare
  intro i k t hi hk h
  have hb (j) (_ : i ≤ j) (hj : j < k) := (hg j ((Nat.cast_le.mpr
    (hj.le.trans hk)).trans h)).1
  have hh := both hF hl hx hn (hg t h).2 hρ (by positivity) hC hi hk h hb
  refine ⟨le_trans ?_ hh.1,hh.2.trans (add_le_add le_rfl hv.test)⟩
  conv_rhs => rw [← sub_add_eq_sub_sub]
  exact sub_le_sub_left hv.score _

end Control

section Family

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

def target (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (F : Ω → Frame d)
    (a : Ω → A) := (Forecasts.info μ v (observe F) a).toReal

def accuracy (j : ℕ) := 1 / ((j:ℝ)+1)
lemma accuracy_pos (j : ℕ) : 0 < accuracy j := by unfold accuracy; positivity

structure Tests (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (F : Ω → Frame d)
    (a : Ω → A) (g : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ k, Measurable (g k)
  integrable : ∀ k, Integrable (g k) μ
  means : ∀ k, target μ v F a - accuracy k < ∫ x, g k x ∂μ

def Uniform (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (F : Ω → Frame d)
    (a : Ω → A) (T : Ω → Ω) (x : Ω) (w : ℕ → Block d)
    (D β : ℝ) (g : ℕ → Ω → ℝ) :=
  ∀ l : ℕ, ∀ᶠ n : ℕ in atTop,
    Controlled (beliefs μ v (tape T a) x) x (cells F w)
      (fun i ↦ Orbit.score T (g l) i x)
      (fun i ↦ Orbit.score T (reading μ v (observe F) a) i x)
      (D*n) (accuracy l * Angular.block β n)

theorem family (B : Record μ v T a) (G : Record μ (pair v (observe F)) T a)
    (ht : Ergodic T μ) (hF : BorelFrame F)
    (hc : ∀ᵐ x ∂μ, connected P F v a T x)
    (hw : ∀ᵐ x ∂μ, approach (widths P v a T x) e) (he : StrictMono e)
    (D : ℝ) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ g : ℕ → Ω → ℝ, Tests μ v F a g ∧ ∀ᵐ x ∂μ,
      Stable F T x (widths P v a T x) D ρ β →
        Uniform μ v F a T x (widths P v a T x) D β g := by
  have hi := FlagTrials.finite B ht hF hc hw he
  have h (k : ℕ) := test B G hi hF hw D
    (sub_lt_self (target μ v F a) (accuracy_pos k))
  choose g cost hm hi' he' hA hp using h
  refine ⟨g,⟨hm,hi',he'⟩,?_⟩
  have hu (k) := on_paths B hF hc hw hβ hρ (hA k) (hp k) (accuracy_pos k)
  filter_upwards [ae_all_iff.mpr hu] with x hx hs k
  exact hx k hs

variable {L : Form d (Y × A)}

theorem one_step (B : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, FlagTrials.link L F v a T x) (he : StrictMono e)
    (hr : Drift μ L v a e) (D : ℝ) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ g : ℕ → Ω → ℝ, Tests μ v F a g ∧ ∀ᵐ x ∂μ,
      Stable F T x (widths (plans B L) v a T x) D ρ β →
        Uniform μ v F a T x (widths (plans B L) v a T x) D β g := by
  obtain ⟨hc,hw⟩ := prefixes B ht h hr
  exact family B (with_flag B hF h) ht hF hc hw he D hβ hρ

end Family

end FlagWindows
end
