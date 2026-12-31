import FlagTrials.Stationary
import FlagTrials.Reports

/-! # One exceptional set for all compatible dyadic resolutions -/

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

section Universal

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

omit [Nonempty A] in
lemma widths_uniform (D : Record μ v T a) (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x)) (e : Block d) (hδ : 0 < δ) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ k ≤ n, ∀ z : Powers d, short n z →
      (Gap (nominal e n) (power z) (exp (δ*n)) ∧ Gap (power z) (nominal e n) (exp (δ*n))) →
        |surprise μ v a T x (report F (power z)) k -
          surprise μ v a T x (report F (nominal e n)) k| ≤
            base d + (d:ℝ)^2*(δ*n) + priceAt n (amount d n) := by
  have h := simultaneous μ (d := d) (fun n k z t x ↦
    (Gap (nominal e n) (power z) (exp (δ*n)) ∧ Gap (power z) (nominal e n) (exp (δ*n))) →
      |surprise μ v a T x (report F (power z)) k -
        surprise μ v a T x (report F (nominal e n)) k| ≤
          FlagTiles.price d (1+exp (δ*n)*FlagTiles.diameter d)+t)
    (fun n k z t ↦ switch D hF hl k _ _ (exp_pos _).le t)
  filter_upwards [h] with x hx
  filter_upwards [hx] with n hn k hk z hz hu
  exact (hn k hk z hz hu).trans (add_le_add (rescale_price d (by positivity)) le_rfl)

omit [Nonempty A] in
theorem every_power (D : Record μ v T a) (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x))
    (hp : ∀ᵐ x ∂μ, Profile μ v a T F x (nominal e) b) :
    ∀ᵐ x ∂μ, ∀ z : ℕ → Powers d, approach (fun n ↦ power (z n)) e →
      Profile μ v a T F x (fun n ↦ power (z n)) b := by
  have h (j : ℕ) := widths_uniform D hF hl e
    (by positivity : 0 < 1/((j:ℝ)+1))
  filter_upwards [ae_all_iff.mpr h,hp] with x hx hm
  intro z hz ε hε
  have h₁ : approach (fun n ↦ power (centered (z n))) e := by
    simpa only [approach,center_root] using hz
  have h₂ : 0 < (d:ℝ)^2+3 := by positivity
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (div_pos hε h₂)
  let δ := 1/((j:ℝ)+1)
  have hd : 0 < δ := by positivity
  have hj' : δ*((d:ℝ)^2+3) < ε := (lt_div_iff₀ h₂).mp hj
  filter_upwards [hx j,short_center hz,approximate h₁ hd,free_const (base d) hd,
    cheap d hd,hm δ hd] with n hn ht hg hf hc hv k hk
  have hw : |surprise μ v a T x (report F (power (centered (z n)))) k -
      surprise μ v a T x (report F (nominal e n)) k| ≤
        base d + (d:ℝ)^2*(δ*n) + priceAt n (amount d n) := hn k hk _ ht hg
  rw [center_report] at hw
  refine (abs_sub_le _ (surprise μ v a T x (report F (nominal e n)) k) _).trans
    ((add_le_add hw (hv k hk)).trans ?_)
  linarith only [hf,hc,mul_le_mul_of_nonneg_right hj'.le (Nat.cast_nonneg (α := ℝ) n)]

end Universal

section Selected

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

def levels (s : Block d) : Powers d := fun i ↦ FlagTiles.level (s i)

def adaptive (F : Ω → Frame d) (w : Ω → ℕ → Block d) (n : ℕ) (x : Ω) :=
  report F (dyadic (w x n)) x

lemma round_m : Measurable (fun r : ℝ ↦ exp (-(FlagTiles.level r:ℝ)*log 2)) := by
  have h : Measurable FlagTiles.level :=
    Int.measurable_floor.comp (((continuous_abs.measurable.comp unitEntry_m).log.neg).div_const _)
  exact Real.measurable_exp.comp (((measurable_of_countable (f := fun n : ℤ ↦ (n:ℝ))).comp
    h).neg.mul_const _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma adaptive_m (hF : BorelFrame F)
    {w : Ω → ℕ → Block d} (hw : ∀ n i, Measurable (fun x ↦ w x n i)) (n : ℕ) :
    Measurable (adaptive F w n) :=
  mesh_m (D := fun x ↦ dyadic (w x n)) (fun i ↦ round_m.comp (hw n i)) hF

def Differs (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (F : Ω → Frame d) (x : Ω) (w : Ω → ℕ → Block d) :=
  ∀ᶠ n in atTop, ∀ k ≤ n,
    |surprise μ v a T x (adaptive F w n) k -
      surprise μ v a T x (report F (dyadic (w x n))) k| ≤ priceAt n (amount d n)

omit [Nonempty A] in
theorem differs (D : Record μ v T a) (hF : BorelFrame F)
    {w : Ω → ℕ → Block d} (hw : ∀ n i, Measurable (fun x ↦ w x n i))
    (hu : ∀ᵐ x ∂μ, approach (w x) e) : ∀ᵐ x ∂μ, Differs μ v a T F x w := by
  filter_upwards [sample_selection D hF (adaptive_m hF hw),hu] with x hx hr
  let z := fun n ↦ levels (w x n)
  have hz : approach (fun n ↦ power (z n)) e := rounded_approach hr
  filter_upwards [hx,short_center hz] with n hn hs k hk
  have he : report F (power (centered (z n))) = report F (dyadic (w x n)) :=
    center_report (z n) F
  have ha := hn k hk _ hs (congrFun he x)
  rw [he] at ha
  exact ha

lemma choice_price (d n : ℕ) :
    priceAt n (amount d n) ≤ log 4 + (3*(d:ℝ)+3)*log (n+2) := by
  refine (Angular.price_le (amount_poly d n)).trans_eq ?_
  push_cast
  ring

omit [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A] in
lemma Differs.transfer {w : Ω → ℕ → Block d}
    (h : Differs μ v a T F x w)
    (hp : Profile μ v a T F x (fun n ↦ dyadic (w x n)) b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ n,
      |surprise μ v a T x (adaptive F w n) k - b*(n-k:ℝ)| ≤ ε*n := by
  intro ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [h,hp _ he,cheap d he] with n hn ht hu k hk
  exact (abs_sub_le _ (surprise μ v a T x (report F (dyadic (w x n))) k) _).trans
    ((add_le_add ((hn k hk).trans hu) (ht k hk)).trans_eq (by ring))

end Selected

end FlagTrials
end
