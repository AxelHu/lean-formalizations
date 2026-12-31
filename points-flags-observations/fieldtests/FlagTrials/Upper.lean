import FlagTrials.Tracking
import FlagTrials.Counting

/-! # Predictable lists and their initial cost -/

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

section Endpoint

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

lemma full_part {p : Ω → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ B : Set Ω, MeasurableSet B ∧ (∀ᵐ x ∂μ, x ∈ B) ∧ ∀ x ∈ B, p x := by
  obtain ⟨S,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Sᶜ,hm.compl,?_,fun x hx ↦ Classical.byContradiction fun hp ↦ hx (hs hp)⟩
  simpa only [ae_iff,mem_compl_iff,not_not,setOf_mem_eq] using hz

lemma gap_m {w : Ω → Block d} (hw : ∀ i, Measurable (fun x ↦ w x i))
    (s : Block d) (b : ℝ) :
    MeasurableSet {x | Gap (w x) s b} := by
  unfold Gap
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le ?_ measurable_const
  exact continuous_abs.measurable.comp ((unitEntry_m.comp (hw i)).mul
    (unitEntry_m.comp (hw j)).inv)

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

def endPrice (d : ℕ) (c b : ℝ) := FlagTiles.price d (1+b*(d*(c*c)))

omit [Nonempty A] in
lemma on_endpoint (D : Record μ v T a) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, connected P F v a T x) (k : ℕ) (s : Block d) (t : ℝ)
    (hc : 0 ≤ c) (hb : 0 ≤ b) :
    μ {x | burden F (T^[k] x) ≤ c ∧ Gap (widths P v a T x k) s b ∧
      ¬surprise μ v a T x (report F s) k ≤ endPrice d c b + t} ≤ mass (-t) := by
  obtain ⟨B,hB,hx,hh⟩ := full_part h
  let J := {x | burden F (T^[k] x) ≤ c} ∩ {x | Gap (widths P v a T x k) s b} ∩ B
  have hm : MeasurableSet J :=
    ((measurableSet_le ((burden_m hF).comp (D.shift.iterate k)) measurable_const).inter
      (gap_m (w := fun x ↦ widths P v a T x k) (fun i ↦
        ((P k).lengths i).comp (past_m D k)) s b)).inter hB
  have hl : MeshCounts.One J (past v a T k) (report F s) (endPrice d c b) :=
    FlagTiles.terminal (P := (P k).K) (a := (P k).s) (G := fun x ↦ F (T^[k] x))
      (fun x hj ↦ hh x hj.2 k) (fun _ hj ↦ hj.1.2) hb
      (fun _ hj ↦ (burden_inv F _).mono hj.1.1)
      (fun _ hj ↦ (burden_bound F _).mono hj.1.1) hc
  refine le_trans (measure_mono_ae ?_) (MeshCounts.one μ (past_m D k) hm (report_m hF s) hl t)
  filter_upwards [hx] with x hx'
  rintro ⟨h₁,h₂,h₃⟩
  exact ⟨⟨⟨h₁,h₂⟩,hx'⟩,h₃⟩

end Endpoint

section Upper

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

omit [Nonempty A] in
lemma upper_start (D : Record μ v T a) (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x))
    (he : Monotone e) (hb : 0 ≤ b) (n : ℕ) (t : ℝ) :
    μ {x | burden F x ≤ b ∧ ¬surprise μ v a T x (report F (nominal e n)) 0 ≤
      toll d (overhead d b) + capacity e*n + t} ≤ mass (-t) := by
  obtain ⟨B,hB,hx,hh⟩ := full_part hl
  have hm := (measurableSet_le (burden_m hF) (measurable_const (a := b))).inter hB
  have hc := count_tiles (B := {x | burden F x ≤ b} ∩ B) (F := F) hb he
    (fun x h ↦ hh x h.2) (fun x h ↦ (burden_bound F x).mono h.1) (past v a T 0) n
  refine le_trans (measure_mono_ae ?_) (MeshCounts.one μ (past_m D 0) hm (report_m hF _) hc t)
  filter_upwards [hx] with x hu
  exact fun h ↦ ⟨⟨h.1,hu⟩,h.2⟩

lemma le_four (t : ℝ) : mass t ≤ 4 * mass t :=
  le_mul_of_one_le_left (zero_le _) (by norm_num)

omit [Nonempty A] in
theorem bounded_cost (D : Record μ v T a) (hF : BorelFrame F)
    (hl : ∀ᵐ x ∂μ, CutRecovery.Lower (F x)) (he : Monotone e) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ᶠ n in atTop,
      surprise μ v a T x (report F (nominal e n)) 0 ≤
        c + capacity e*n + priceAt n (n+1) := by
  have h (k : ℕ) := MeshCounts.together (N := fun n ↦ n+1) μ
    (fun n _ t x ↦ burden F x ≤ k → surprise μ v a T x (report F (nominal e n)) 0 ≤
      toll d (overhead d k) + capacity e*n + t)
    (fun n _ t ↦ by
      simp only [Classical.not_imp]
      exact (upper_start D hF hl he (Nat.cast_nonneg k) n t).trans (le_four _))
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨k,hk⟩ := exists_nat_gt (burden F x)
  refine ⟨toll d (overhead d k),?_⟩
  filter_upwards [hx k] with n hn
  exact hn 0 hk.le

theorem free_price (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, priceAt n (n+1) ≤ ε*n := by
  have ht := Angular.negligible (N := fun n ↦ n+1) (d := 1) (β := 1) one_pos
    (Eventually.of_forall fun n ↦ by simp)
  simp only [Real.rpow_one] at ht
  filter_upwards [ht.eventually (gt_mem_nhds h),eventually_gt_atTop 0] with n hn hp
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hn).le

lemma free_const (c : ℝ) (h : 0 < ε) : ∀ᶠ n : ℕ in atTop, c < ε*n :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop h).eventually (eventually_gt_atTop c)

end Upper

end FlagTrials
end
