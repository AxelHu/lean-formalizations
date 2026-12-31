import FlagTrials.Upper

/-! # Finite information even for general innovations -/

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

section Gain

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

theorem gain (D : Record μ v T a) (ht : Ergodic T μ) (P : Plans d Y A)
    (hF : BorelFrame F) (e : Block d) (hc : Wagers.Below c (Forecasts.info μ v (observe F) a)) :
    ∃ (f : Ω → ℝ) (C : ℝ), c < (∫ x, f x ∂μ) ∧ 0 ≤ C ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ Orbit.score T f n x / n) atTop (𝓝 (∫ x, f x ∂μ)) ∧
      ∀ᶠ n in atTop, Orbit.score T f n x -
        C * (trial P hF (nominal e n) 0 n).miss v (observe F) a T x - priceAt n (n+1) ≤
        surprise μ v a T x (report F (nominal e n)) 0 := by
  obtain ⟨g,b,L,hg,hfair,hmean⟩ := Wagers.earn (μ := μ) (K := posterior μ v a)
    D.observable (observe_m hF) D.letter hc
  let f := Wagers.read g v a (observe F)
  have hm : Measurable f := hg.measurable.comp
    ((D.observable.prodMk (observe_m hF)).prodMk D.letter)
  have hi : Integrable f μ := Wagers.int hm (fun x ↦ hg.bound _)
  let Q := fun n ↦ trial P hF (nominal e n) 0 n
  have hp := MeshCounts.together (N := fun n ↦ n+1) μ (fun n _ t x ↦
    Forecasts.score v a T (Q n).label ((Q n).use D g) 0 n x - t ≤
      Forecasts.profit μ v a T (Q n).label 0 n x) (fun n _ t ↦
        (Forecasts.predict D (Q n).label_m ((Q n).use_m D hg.measurable)
          ((Q n).safe D hfair) 0 n t).trans (le_four _))
  refine ⟨f,2*b+L+1,hmean,by linarith only [hg.rate,hg.cost],?_⟩
  filter_upwards [hp,Orbit.limit ht hm hi,ae_all_iff.mpr (Forecasts.state D)] with x hx hh hu
  refine ⟨hh,?_⟩
  filter_upwards [hx] with n hn
  have h₁ := (Q n).tracking D (z := observe F) hg hu
  have h₂ := hn 0
  have h₃ := zero_price (belief μ v (tape T a) n x) (Q n).label x
  have hs : (Q n).stop = n := zero_add n
  have h₀ : Orbit.score T f 0 x = 0 := by simp [Orbit.score]
  rw [hs] at h₁
  change Orbit.score T f n x - Orbit.score T f 0 x -
    Forecasts.score v a T (Q n).label ((Q n).use D g) 0 n x ≤ _ at h₁
  rw [Forecasts.profit,zero_add] at h₂
  change Orbit.score T f n x - _ * (Q n).miss v (observe F) a T x - _ ≤
    loss (belief μ v (tape T a) 0 x) (Q n).label x
  linarith only [h₀,h₁,h₂,h₃]

end Gain

section Capacity

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

theorem capacity_bound (D : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, connected P F v a T x)
    (hu : ∀ᵐ x ∂μ, approach (widths P v a T x) e) (he : StrictMono e) :
    Forecasts.info μ v (observe F) a ≤ ENNReal.ofReal (capacity e) := by
  by_contra! hbad
  have hc : Wagers.Below (capacity e) (Forecasts.info μ v (observe F) a) := by
    by_cases hi : Forecasts.info μ v (observe F) a = ∞
    · exact .inl hi
    exact .inr (by simpa only [ENNReal.toReal_ofReal (capacity_nn e)] using
      (ENNReal.toReal_strict_mono hi hbad))
  obtain ⟨f,C,hm,hC,hg⟩ := gain D ht P hF e hc
  have hr := bounded_cost D hF (h.mono fun _ hx ↦ lower_of hx) he.monotone
  obtain ⟨x,⟨hf,hp⟩,hx,hh⟩ :=
    (hg.and ((small_miss ht hF h hu he).and hr)).exists
  obtain ⟨c,h'⟩ := hh
  let m := ∫ x, f x ∂μ
  let ε := (m-capacity e)/(C+4)
  have hε : 0 < ε := div_pos (sub_pos.mpr hm) (by positivity)
  have h₀ : ε*(C+4) = m-capacity e := div_mul_cancel₀ _ (by positivity)
  have h₁ := hf.eventually (lt_mem_nhds (show m-ε < ∫ x, f x ∂μ from sub_lt_self _ hε))
  obtain ⟨n,hn,ht',hp',hx',hh',hf'⟩ := ((eventually_gt_atTop 0).and
    ((free_const c hε).and ((free_price hε).and
      ((hx ε hε).and (h'.and (hp.and h₁)))))).exists
  have hm' := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hf'.2
  have h₂ := congrArg (fun y : ℝ ↦ y*n) h₀
  dsimp only at h₂
  linarith only [hm',h₂,ht',hp',hh',hf'.1,mul_le_mul_of_nonneg_left (hx' n le_rfl) hC]

theorem finite (D : Record μ v T a) (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, connected P F v a T x)
    (hu : ∀ᵐ x ∂μ, approach (widths P v a T x) e) (he : StrictMono e) :
    Forecasts.info μ v (observe F) a ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (capacity_bound D ht hF h hu he)

end Capacity

end FlagTrials
end
