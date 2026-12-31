import FieldTrials.Clocks

/-! # Uniform exchange on all contracting rows -/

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

section Shared

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {V : Type*} [MeasurableSpace V] {W : ℕ → Type*} [∀ l, MeasurableSpace (W l)]
    {l t : ℕ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [∀ l, StandardBorelSpace (W l)] [Countable V] [MeasurableSingletonClass V]

variable {M : Menu d Ω V W}

def Shared (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Charts d Ω Y A J)
    (X : Ω → Frame d) (M : Menu d Ω V W) (w : ℕ → Block d)
    (D β : ℝ) (x : Ω) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i l t : ℕ, ∀ hi : i ≤ l,
    (i:ℝ) ≤ D*n → l ≤ n^2 → t ≤ n^2 →
    Shrinks (relative_width (power (bits (w t))) (power (bits (w i)))) →
    sharedAt μ U X M n (timeAt w hi t) x (ε * Angular.block β n)

omit [StandardBorelSpace Ω] [Nonempty Ω]
    [IsProbabilityMeasure μ] in
lemma uniform_clock {b : ℕ} (hb' : 0 < b)
    (Win : ℕ → Clock d → Ω → ℝ → ℝ → Prop)
    (bigger : ∀ n r x, ∀ {s t c : ℝ}, Win n r x s t → s ≤ c → t ≤ c → Win n r x c c)
    (hh₀ : ∀ n (r : Clock d) H c, μ {x | ¬(Shrinks (relative_width r.coarse r.first) →
      x ∈ preciseAt X P v a T E C H r.first r.i → Win n r x (toll d b H) c)} ≤ 4*mass (-c))
    (hβ : 0 < β) (D ρ : ℝ) (e : Block d) :
    ∀ᵐ x ∂μ, x ∈ E → approach (widths P v a T x) e →
      Stable X T x (widths P v a T x) D ρ β →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i l t : ℕ, ∀ hi : i ≤ l,
        (i:ℝ) ≤ D*n → l ≤ n^2 → t ≤ n^2 →
        Shrinks (relative_width (power (bits (widths P v a T x t)))
          (power (bits (widths P v a T x i)))) →
        Win n (timeAt (widths P v a T x) hi t) x
          (ε * Angular.block β n) (ε * Angular.block β n) := by
  have ho : (0:ℝ) < 1 := by norm_num
  let η := fun l ↦ prec d 1 1 0 ho ho l
  have hh (l : ℕ) := MeshCounts.together (N := triples d) μ (fun n i c x ↦
    let r := alarm (lookup d n i)
    let H := η l * Angular.block β n
    Shrinks (relative_width r.coarse r.first) →
    x ∈ preciseAt X P v a T E C H r.first r.i →
    Win n r x (toll d b H) c)
    (fun n i c ↦ hh₀ n (alarm (lookup d n i)) _ c)
  filter_upwards [ae_all_iff.mpr hh] with x hx hE hw hb ε hε
  obtain ⟨z,hz⟩ := exists_nat_one_div_lt hε
  change accuracy z < ε at hz
  have hy := margin d ho ho z
  have hh' := conversion_rates b hb' hy hβ
  have ht := FlagWindows.small (g := fun n ↦ priceAt n (triples d n)) hβ
    (negligible hβ (Eventually.of_forall (triple_poly d))) hε
  filter_upwards [hx z,hh',ht,eventually_short hw,keep hE hb P v a C hβ hy.pos] with
    n hn hc' hp hj hk i l t hi hir hl hq hr
  obtain ⟨j,hj⟩ := ring_at hj hi hl hq
  have hl' := hn j
  rw [hj] at hl'
  have hs := hl' hr (hk i hir)
  have hsmall := mul_le_mul_of_nonneg_right hz.le
    (Nat.cast_nonneg (α := ℝ) (Angular.block β n))
  have ht' : toll d b (η z*Angular.block β n) ≤
      accuracy z*Angular.block β n := max_le hc'.1 hc'.2
  exact bigger _ _ _ hs (ht'.trans hsmall) hp

lemma shared_on (B : Record μ v T a) (hX : BorelFrame X)
    (he : MeasurableSet E) (hc : 0 ≤ C)
    (h : ∀ x ∈ E, Regular U X P v a T C x)
    (hm : Refines M v a T) (hβ : 0 < β) (D ρ : ℝ) (e : Block d) :
    ∀ᵐ x ∂μ, x ∈ E → approach (widths P v a T x) e →
      Stable X T x (widths P v a T x) D ρ β →
      Shared μ U X M (widths P v a T x) D β x := by
  have hh := uniform_clock (b := Fintype.card J) Fintype.card_pos
    (fun n r x s t ↦ sharedAt μ U X M n r x (s+t))
    (fun _ _ _ {_ _ _} h h₀ h₁ ↦ Exchangeable.mono h (add_le_add h₀ h₁))
    (on_clock B hX he hc h M hm) hβ D ρ e
  filter_upwards [hh] with x hx hE hw hb ε hε
  filter_upwards [hx hE hw hb _ (half_pos hε)] with n hn i l t hi hir hl ht hr
  exact Exchangeable.mono (hn i l t hi hir hl ht hr) (by linarith)

end Shared

section Full

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {V : Type*} [MeasurableSpace V] {W : ℕ → Type*} [∀ l, MeasurableSpace (W l)]
    {l t : ℕ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [∀ l, StandardBorelSpace (W l)] [Countable V] [MeasurableSingletonClass V]

variable {M : Menu d Ω V W}

variable {G : Form d (Y × A)}

theorem shared (B : Record μ v T a) (ht : Ergodic T μ) (hX : BorelFrame X)
    (h : ∀ᵐ x ∂μ, FlagTrials.link G X v a T x) (hr : Drift μ G v a e)
    (hc : 0 ≤ C) (hp : ∀ᵐ x ∂μ, Paired U X v a T C x)
    (hm : Refines M v a T) (hβ : 0 < β) (D ρ : ℝ) :
    ∀ᵐ x ∂μ, Stable X T x (widths (plans B G) v a T x) D ρ β →
      Shared μ U X M (widths (plans B G) v a T x) D β x := by
  obtain ⟨ha,hw⟩ := prefixes B ht h hr
  obtain ⟨E,he,hb,hl⟩ := full_part ((ha.and hp).mono
    (fun x hx ↦ show Regular U X (plans B G) v a T C x from hx))
  filter_upwards [hb,hw,shared_on B hX he hc hl hm hβ D ρ e] with x hx hy hz
  exact hz hx hy

variable {Q : ℕ → Clock d → Ω → V}

def prefix_menu (B : Record μ v T a) (hq : ∀ n r, Measurable (Q n r)) :
    Menu d Ω V (History Y A) where
  side _ r := past v a T r.l
  test := Q
  side_m _ _ := past_m B _
  test_m := hq

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [Countable V] [MeasurableSingletonClass V] in
lemma knows (B : Record μ v T a) (hq : ∀ n r, Measurable (Q n r)) :
    Refines (prefix_menu B hq) v a T := by
  intro n r
  exact ⟨fun y ↦ (y.1,fun j ↦ y.2 (Fin.castLE r.early j)),fun _ ↦ rfl⟩

end Full

end FieldTrials
end
