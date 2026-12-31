import FieldTrials.Prefix

/-! # A test determined on the retained part of a physical mesh -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FieldTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials
open FlagWindows

section Charge

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A]
    [Countable V] [MeasurableSingletonClass V] [Countable W] [MeasurableSingletonClass W]
    {G : Form d (Y × A)}

/-- Q is a sampled observation, S a test and good the region on which
the test can be recovered. The three functions are fixed per clock. -/
structure Test (d : ℕ) (Ω V W : Type*)
    [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W] where
  Q : ℕ → Clock d → Ω → V
  S : ℕ → Clock d → Ω → W
  good : ℕ → Clock d → Set Ω
  Q_m : ∀ n r, Measurable (Q n r)
  S_m : ∀ n r, Measurable (S n r)
  good_m : ∀ n r, MeasurableSet (good n r)

def stamp (U : Charts d Ω Y A J) (r : Clock d) :=
  LocalTiles.address (U.number r.i) (U.frame r.i) (relative_width r.coarse r.first)

def Decodes (B : Test d Ω V W) (U : Charts d Ω Y A J) (X : Ω → Frame d)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) :=
  ∀ n r, ∀ x ∈ B.good n r, ∀ y ∈ B.good n r, past v a T r.i x = past v a T r.i y →
    B.Q n r x = B.Q n r y → report X r.coarse x = report X r.coarse y →
    stamp U r x = stamp U r y → B.S n r x = B.S n r y

def gainAt (B : Test d Ω V W) (U : Charts d Ω Y A J) (X : Ω → Frame d)
    (p : ℕ → Measure Ω) (n : ℕ) (r : Clock d) (x : Ω) :=
  MeshCounts.gain (p r.i) (p r.l) (report X r.coarse) x +
    movement (p r.i) (p r.l) (stamp U r) (B.S n r) x -
    MeshCounts.gain (p r.i) (p r.l) (pair (B.Q n r) (report X r.coarse)) x

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] in
lemma restrict {A B : Type*} {f : Ω → A} {g : Ω → B}
    (h : MeshCounts.On E v f g C) (E' : Set Ω) :
    MeshCounts.On (E ∩ E') v f g C := by
  intro y b
  obtain ⟨s,hs,he⟩ := h y b
  exact ⟨s,hs,fun x hx hi ↦ he x ⟨hx.1,hx.2.1⟩ hi⟩

variable {B : Test d Ω V W}

lemma gain_bound (D : Record μ v T a) (hX : BorelFrame X)
    (he : MeasurableSet E) (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (hd : Decodes B U X v a T) (n : ℕ) (r : Clock d) (H c : ℝ) :
    μ {x | ¬(Shrinks (relative_width r.coarse r.first) →
      x ∈ preciseAt X P v a T E C H r.first r.i → x ∈ B.good n r →
      gainAt B U X (beliefs μ v (tape T a) x) n r x ≤
        2*toll d (Fintype.card J) H+4*c)} ≤ 4*mass (-c) := by
  by_cases hs : Shrinks (relative_width r.coarse r.first)
  · obtain ⟨ha,hb⟩ := two_lists hc h r.i r.coarse r.first H hs
    have hp := MeshCounts.add_step μ D.observable (measurable_tape D.shift D.letter)
      r.early (report_m hX _) (B.Q_m n r) (B.S_m n r) (pair_m (U.number_m _)
        (report_m (U.frame_m _) (relative_width r.coarse r.first)))
      ((precise_m D hX P he _ _ _ _).inter (B.good_m n r))
      (restrict ha _) (restrict hb _) (fun x hx y hy ↦ hd n r x hx.2 y hy.2) c
    refine (measure_mono ?_).trans hp
    intro x hx h'
    apply hx
    intro _ hx' hgood
    specialize h' ⟨hx',hgood⟩
    have convert_bound (a b c d e : ℝ) (h : a+b-d-d-4*e ≤ c) :
        a+b-c ≤ 2*d+4*e := by linarith
    exact convert_bound _ _ _ _ _ h'
  simp [hs]

end Charge

section Balance

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A]
    [Countable V] [MeasurableSingletonClass V] [Countable W] [MeasurableSingletonClass W]
    {G : Form d (Y × A)}

variable {B : Test d Ω V W}

def Gains (B : Test d Ω V W) (U : Charts d Ω Y A J) (X : Ω → Frame d)
    (p : ℕ → Measure Ω) (w : ℕ → Block d) (D β ρ σ : ℝ) (x : Ω) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i l t : ℕ, ∀ hi : i ≤ l,
    i ≤ t → (l:ℝ) ≤ D*n → (t:ℝ) ≤ D*n →
    i = t ∨ σ*Angular.block β n ≤ ρ*((t:ℝ)-i) →
    x ∈ B.good n (timeAt w hi t) →
    gainAt B U X p n (timeAt w hi t) x ≤ ε * Angular.block β n

theorem add_step (A₀ : Record μ v T a) (ht : Ergodic T μ) (hX : BorelFrame X)
    (h : ∀ᵐ x ∂μ, FlagTrials.link G X v a T x) (hr : Drift μ G v a e)
    (hc : 0 ≤ C) (hp : ∀ᵐ x ∂μ, Paired U X v a T C x)
    (hd : Decodes B U X v a T) (hβ : 0 < β) (hσ : 0 < σ) (D ρ : ℝ) :
    ∀ᵐ x ∂μ, Stable X T x (widths (plans A₀ G) v a T x) D ρ β →
      Gains B U X (beliefs μ v (tape T a) x) (widths (plans A₀ G) v a T x) D β ρ σ x := by
  obtain ⟨ha,hw⟩ := prefixes A₀ ht h hr
  obtain ⟨E,he,hb,hl⟩ := full_part ((ha.and hp).mono
    (fun x hx ↦ show Regular U X (plans A₀ G) v a T C x from hx))
  have hh := uniform_clock (b := Fintype.card J) Fintype.card_pos
    (fun n r x s c ↦ x ∈ B.good n r →
      gainAt B U X (beliefs μ v (tape T a) x) n r x ≤ 2*s+4*c)
    (fun _ _ _ {_ _ _} hh h₀ h₁ hx ↦
      (hh hx).trans (by linarith only [h₀,h₁]))
    (gain_bound A₀ hX he hc hl hd) hβ D ρ e
  filter_upwards [hb,hw,hh] with x hx hy hz hs ε he'
  filter_upwards [hz hx hy hs _ (by positivity : 0 < ε/6),shrinks hs hβ hσ,
    early_enough D] with n hn hs' hD i l t hi hit hl' ht' hg hgood
  have h₀ := (Nat.cast_le.mpr hi).trans hl'
  refine (hn i l t hi h₀ (hD _ hl') (hD _ ht') (hs' i t hit ht' hg) hgood).trans_eq ?_
  ring

end Balance

end FieldTrials
end
