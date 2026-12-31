import FlagWindows.Menus

/-! # Simultaneous charges for terminal and reverse precision -/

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

section Pricing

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

variable {r : Block d}

omit [Nonempty A] in
lemma remainder (B : Record μ v T a) (hF : BorelFrame F)
    (hc : ∀ᵐ x ∂μ, connected P F v a T x) (s : Block d) (j : ℕ) (H p : ℝ) :
    μ {x | ¬(burden F (T^[j] x) ≤ exp H →
      Gap (widths P v a T x j) s 2 →
      surprise μ v a T x (report F s) j ≤ endPrice d (exp H) 2 + p)} ≤ 4 * mass (-p) := by
  simp only [Classical.not_imp]
  exact (on_endpoint B hF hc j s p (exp_pos _).le (by norm_num)).trans (le_four _)

def conversion (d : ℕ) (H : ℝ) :=
  FlagTiles.price d (1+(4*exp H)*FlagTiles.diameter d)

omit [Nonempty A] in
lemma compare (B : Record μ v T a) (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x)) (s r : Block d) (j : ℕ) (H p : ℝ) :
    μ {x | ¬(Gap s r (4*exp H) → extra (belief μ v (tape T a) j x)
      (report F s) (report F r) x ≤ conversion d H + p)} ≤ 4 * mass (-p) := by
  by_cases hu : Gap s r (4*exp H)
  · obtain ⟨J,hJ,hm,hh⟩ := full_part hl
    have he := MeshCounts.bound μ (past_m B j) hJ (report_m hF s) (report_m hF r)
      (conditional_mesh _ hh hu (by positivity)) p
    refine le_trans (measure_mono_ae ?_) (he.trans (le_four _))
    filter_upwards [hm] with x hx
    exact fun hn ↦ ⟨hx,fun hv ↦ hn (fun _ ↦ hv)⟩
  simp [hu]

omit [Nonempty A] [StandardBorelSpace A] [StandardBorelSpace Y] in
theorem all_positive (B : Record μ v T a) (hF : BorelFrame F) :
    ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ s r : Block d, seen (belief μ v (tape T a) j x)
      (pair (cellAt F s) (cellAt F r)) x := by
  have h : ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ z z' : Powers d, seen (post μ (past v a T j) x)
      (pair (report F (power z)) (report F (power z'))) x :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun z' ↦
      post_positive μ (past_m B j) (pair_m (report_m hF _) (report_m hF _))
  filter_upwards [h] with x hx j s r
  exact hx j (levels s) (levels r)

end Pricing

section Offers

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

omit [Nonempty A] in
theorem all_ends (B : Record μ v T a) (hF : BorelFrame F)
    (hc : ∀ᵐ x ∂μ, connected P F v a T x)
    (hw : ∀ᵐ x ∂μ, approach (widths P v a T x) e) (D : ℝ) (L : ℕ → ℝ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ D*n → burden F (T^[t] x) ≤ exp (L n) →
      surprise μ v a T x (cellAt F (widths P v a T x t)) t ≤
        endPrice d (exp (L n)) 2 + tests d n := by
  have hp := simultaneously (d := d) μ (fun n i _ z _ h x ↦
    burden F (T^[i] x) ≤ exp (L n) → Gap (widths P v a T x i) (power z) 2 →
      surprise μ v a T x (report F (power z)) i ≤ endPrice d (exp (L n)) 2 + h)
    (fun n i _ z _ t ↦ remainder B hF hc (power z) i (L n) t)
  filter_upwards [hw,hp] with x hx hu
  filter_upwards [hu,eventually_short hx,early_enough D] with n hn hz hh t ht hb
  have ht' := hh _ ht
  have h' := hz t ht'
  have ha := hn t ht' t ht' _ _ h' h' hb (bits_up _)
  rw [same_cell] at ha
  exact ha

omit [Nonempty A] in
theorem all_coarse (B : Record μ v T a) (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x))
    (hw : ∀ᵐ x ∂μ, approach (widths P v a T x) e)
    (D : ℝ) (L : ℕ → ℝ) (hρ : 0 ≤ ρ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j t u : ℕ, (j:ℝ) ≤ D*n → t ≤ u → (u:ℝ) ≤ D*n →
      envelope (widths P v a T x) ρ (L n) u →
      extra (belief μ v (tape T a) j x) (cellAt F (widths P v a T x u))
        (cellAt F (widths P v a T x t)) x ≤ conversion d (L n) + tests d n := by
  have hp := simultaneously (d := d) μ (fun n i _ z z' h x ↦
    Gap (power z) (power z') (4*exp (L n)) →
      extra (belief μ v (tape T a) i x) (report F (power z)) (report F (power z')) x ≤
        conversion d (L n) + h)
    (fun n i _ z z' t ↦ compare B hF hl (power z) (power z') i (L n) t)
  filter_upwards [hw,hp] with x hx hu
  filter_upwards [hu,eventually_short hx,early_enough D] with n hn hz hh j t u hj ht ht' hg
  have h' := hh _ ht'
  have hv := hn j (hh _ hj) j (hh _ hj) _ _ (hz _ h') (hz _ (ht.trans h'))
  have h₁ := to_coarse hg hρ ht
  simp only [same_cell] at hv
  apply hv
  intro i l hi
  rw [same_width,same_width]
  exact h₁ i l hi

end Offers

end FlagWindows
end
