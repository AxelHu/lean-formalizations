import FlagWindows.Control

/-! # End precision and the sum along a chain -/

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

section Ends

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

/-- All appearances of the same endpoint use the same physical report. -/
def Uses (J : ℕ → Run Ω (FlagTiles.Label d) W) (K : ℕ → ℕ) (F : Ω → Frame d)
    (w : ℕ → Block d) (D : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ j < K n + (J n).lag,
    ((J n).time j:ℝ) ≤ D*n ∧ (J n).mesh j = cells F w ((J n).time j)

omit [StandardBorelSpace A] [StandardBorelSpace Y] [Nonempty A] in
theorem end_rate (hp : Profile μ v a T F x (fun n ↦ dyadic (w n)) b) :
    Tendsto (fun t ↦ value (beliefs μ v (tape T a) x) x (cells F w) 0 t / t)
      atTop (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp (ε/2) (by positivity),eventually_gt_atTop 0] with n hn hn'
  have ht := hn 0 (Nat.zero_le _)
  rw [Nat.cast_zero,sub_zero] at ht
  have hn'' : 0 < (n:ℝ) := by positivity
  change dist (surprise μ v a T x (report F (dyadic (w n))) 0 / n) b < ε
  rw [Real.dist_eq,div_sub' hn''.ne',mul_comm (n:ℝ) b,abs_div,abs_of_pos hn'',div_lt_iff₀ hn'']
  exact ht.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn'')

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma ends (hj : Uses J K F w D)
    (hD : 0 ≤ D)
    (ht : Tendsto (fun t ↦ value p x (cells F w) 0 t / t) atTop (𝓝 b)) :
    EndsAt J K p x b D := by
  intro ε hε
  filter_upwards [hj,uniform_prefix ht hD hε] with n hn hu j h
  obtain ⟨he,hm⟩ := hn j (by omega)
  refine ⟨he,?_⟩
  rw [Run.surprise,hm]
  exact hu _ he

end Ends

section Rows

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

def Ordered (J : ℕ → Run Ω (FlagTiles.Label d) W) (K : ℕ → ℕ) :=
  ∀ᶠ n in atTop, ∀ j < K n, (J n).time j ≤ (J n).time (j+(J n).lag)

def Covered (J : ℕ → Run Ω (FlagTiles.Label d) W) (K : ℕ → ℕ)
    (p : ℕ → Measure Ω) (x : Ω) (β : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j < K n, (J n).predict p x j ≤ δ * Angular.block β n

omit [StandardBorelSpace Y] in
lemma Uniform.rows (hs : Uniform μ v F a T x w D β g)
    (hj : Uses J K F w D) (ho : Ordered J K)
    (hp : Covered J K (beliefs μ v (tape T a) x) x β)
    {l : ℕ} (hl : 2 * accuracy l ≤ δ) :
    Rows J K (beliefs μ v (tape T a) x) x β δ (fun i ↦ Orbit.score T (g l) i x) := by
  have hh : accuracy l ≤ δ := by linarith only [hl,accuracy_pos l]
  have hd : 0 < δ := (accuracy_pos l).trans_le hh
  filter_upwards [hj,ho,hp δ hd,hs l] with n hn hn' hv hu j hk
  obtain ⟨_,h₀⟩ := hn j (by omega)
  obtain ⟨ht,h₁⟩ := hn (j+(J n).lag) (by omega)
  have h₂ := hn' j hk
  have hz : (0:ℝ) ≤ D*n := (Nat.cast_nonneg _).trans ht
  have hc := hu.coarse 0 _ _ (by simpa only [Nat.cast_zero] using hz) h₂ ht
  have hf := (hu.fine h₂ ht).1
  have hb : 0 ≤ (Angular.block β n:ℝ) := Nat.cast_nonneg _
  refine ⟨h₂,?_,?_,hv j hk⟩
  · rw [Run.overhang,h₀,h₁]
    exact hc.trans (mul_le_mul_of_nonneg_right hh hb)
  rw [Run.advance,h₀,h₁]
  refine le_trans (sub_le_sub_left ?_ _) hf
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl hb

omit [StandardBorelSpace Y] in
theorem rows (hg : Tests μ v F a g) (hs : Uniform μ v F a T x w D β g)
    (hj : Uses J K F w D) (ho : Ordered J K)
    (hp : Covered J K (beliefs μ v (tape T a) x) x β)
    (he : 0 < ε) :
    ∃ l, target μ v F a - ε ≤ (∫ x, g l x ∂μ) ∧
      Rows J K (beliefs μ v (tape T a) x) x β ε (fun t ↦ Orbit.score T (g l) t x) := by
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show 0 < ε/2 by positivity)
  change accuracy l < ε/2 at hl
  exact ⟨l,le_trans (sub_le_sub_left (by linarith : accuracy l ≤ ε) _) (hg.means l).le,
    hs.rows hj ho hp (by linarith)⟩

end Rows

end FlagWindows
end
