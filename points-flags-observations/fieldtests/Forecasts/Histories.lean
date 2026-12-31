import Increments.Decoder
import Angular.Stationary

/-! # Keeping the original record and every observed letter -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Histories

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

abbrev History (Y A : Type*) (n : ℕ) := Y × (Fin n → A)

def past (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (n : ℕ) :=
  Angular.before v (tape T a) n

lemma past_m (D : Record μ v T a) (n : ℕ) : Measurable (past v a T n) :=
  before_m D.observable (measurable_tape D.shift D.letter) n

def extend (z : History Y A i) (b : A) : History Y A (i+1) :=
  (z.1,Fin.snoc (α := fun _ ↦ A) z.2 b)

omit [MeasurableSpace Ω] in
lemma extend_m {B : Type*} [MeasurableSpace B] {h : B → History Y A i} {b : B → A}
    (hh : Measurable h) (hb : Measurable b) :
    Measurable (fun x ↦ extend (h x) (b x)) := by
  refine hh.fst.prodMk (measurable_pi_lambda _ fun j ↦ ?_)
  induction j using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using (show Measurable (fun x ↦ b x) from hb)
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp hh.snd

omit [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] in
lemma past_succ (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (x : Ω) (n : ℕ) :
    past v a T (n+1) x = extend (past v a T n x) (a (T^[n] x)) := by
  refine Prod.ext rfl ?_
  funext j
  induction j using Fin.lastCases with
  | last => simp only [extend,Fin.snoc_last]; rfl
  | cast j => simp only [extend,Fin.snoc_castSucc]; rfl

def current (D : Record μ v T a) : ∀ n, History Y A n → Y
  | 0 => Prod.fst
  | n+1 => fun z ↦ D.pull (current D n (shorten (Nat.le_succ n) z),z.2 (Fin.last n))

lemma current_m (D : Record μ v T a) (n : ℕ) : Measurable (current D n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact D.map_pull.comp ((ih.comp (shorten_m (Nat.le_succ n))).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd))

lemma state [IsProbabilityMeasure μ] (D : Record μ v T a) (n : ℕ) :
    ∀ᵐ x ∂μ, current D n (past v a T n x) = v (T^[n] x) := by
  induction n with
  | zero => exact ae_of_all _ fun _ ↦ rfl
  | succ n ih =>
    have h : MeasurePreserving T μ μ := ⟨D.shift,D.stationary⟩
    filter_upwards [ih,(h.iterate n).quasiMeasurePreserving.ae D.backward] with x hx h₁
    rw [Function.iterate_succ_apply',h₁,← hx]
    rfl

end Histories

section Extend

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

open FlagRecovery.PositionTail.Mask

omit [StandardBorelSpace Y] in

lemma average_eq (hv : Measurable v) {F : Y × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (v x,x) ∂μ) = ∫⁻ x, ∫⁻ z, F (v x,z) ∂posterior μ v id (v x) ∂μ := by
  simpa only [mul_one,FlagRecovery.Decoder.average,id_eq] using
    posterior_integral (μ := μ) hv measurable_id hf (measurable_const (a := (1:ℝ≥0∞)))

omit [StandardBorelSpace Y] in
lemma draw (D : Record μ v T a) :
    ∀ᵐ y ∂μ.map v, ∀ f : A × Ω → ℝ≥0∞, Measurable f →
      (∫⁻ x, f (a x,T x) ∂posterior μ v id y) =
      ∫⁻ b, ∫⁻ z, f (b,z) ∂posterior μ v id (D.pull (y,b)) ∂posterior μ v a y := by
  have hp := D.pair_posterior measurable_id
  have hq := posterior_map (μ := μ) D.observable measurable_id (D.letter.prodMk D.shift)
  filter_upwards [hp,hq] with y hp hq
  intro f hf
  change _ = ((posterior μ v id).map (fun x ↦ (a x,T x))) y at hq
  rw [Kernel.map_apply _ (D.letter.prodMk D.shift)] at hq
  rw [← lintegral_map hf (D.letter.prodMk D.shift),← hq]
  change (∫⁻ z, f z ∂posterior μ v (fun x ↦ (a x,id (T x))) y) = _
  rw [hp,Kernel.lintegral_compProd _ _ _ hf]
  simp only [Kernel.comap_apply]

lemma replace_tail (D : Record μ v T a) :
    ∀ᵐ y ∂μ.map v, ∀ f : A × Ω → ℝ≥0∞, Measurable f →
      (∫⁻ x, f (a x,T x) ∂posterior μ v id y) =
      ∫⁻ x, ∫⁻ z, f (a x,z) ∂posterior μ v id (v (T x)) ∂posterior μ v id y := by
  filter_upwards [draw D,Signal.recenter D (posterior_fibre μ D.observable)] with y hd hf
  intro f hm
  let F (z : A × Ω) := ∫⁻ q, f (z.1,q) ∂posterior μ v id (v z.2)
  have hF : Measurable F := by
    let κ : Kernel (A × Ω) Ω := (posterior μ v id).comap (v ∘ Prod.snd : A × Ω → Y)
      (D.observable.comp measurable_snd)
    exact Measurable.lintegral_kernel_prod_right' (κ := κ)
      (hm.comp (measurable_fst.fst.prodMk measurable_snd))
  change _ = ∫⁻ x, F (a x,T x) ∂posterior μ v id y
  rw [hd f hm,hd F hF]
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with b hb
  have h : ∀ᵐ x ∂posterior μ v id (D.pull (y,b)),
      F (b,x) = ∫⁻ z, f (b,z) ∂posterior μ v id (D.pull (y,b)) := by
    filter_upwards [hb] with x hx
    simp only [F,hx]
  rw [lintegral_congr_ae h,lintegral_const,measure_univ,mul_one]

end Extend

section Reset

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

theorem fresh_tail (D : Record μ v T a) (i : ℕ) {F : History Y A i × Ω → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ x, F (past v a T i x,T^[i] x) ∂μ) =
    ∫⁻ x, ∫⁻ z, F (past v a T i x,z) ∂posterior μ v id (v (T^[i] x)) ∂μ := by
  induction i with
  | zero =>
    let H (b : Y × Ω) := F ((b.1,Fin.elim0),b.2)
    have hm : Measurable H :=
      hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have he (x : Ω) : past v a T 0 x = (v x,Fin.elim0) := by
      exact Prod.ext rfl (Subsingleton.elim _ _)
    simp_rw [he]
    exact average_eq D.observable hm
  | succ n ih =>
    let H (p : History Y A n × Ω) := F (extend p.1 (a p.2),T p.2)
    let R (p : History Y A n × Ω) :=
      ∫⁻ z, F (extend p.1 (a p.2),z) ∂posterior μ v id (v (T p.2))
    have hh : Measurable H := hf.comp
      ((extend_m measurable_fst (D.letter.comp measurable_snd)).prodMk
        (D.shift.comp measurable_snd))
    have hr : Measurable R := by
      let κ : Kernel (History Y A n × Ω) Ω := (posterior μ v id).comap
        (v ∘ T ∘ Prod.snd) (D.observable.comp (D.shift.comp measurable_snd))
      exact Measurable.lintegral_kernel_prod_right' (κ := κ)
        (hf.comp ((extend_m measurable_fst.fst (D.letter.comp measurable_fst.snd)).prodMk
          measurable_snd))
    simp_rw [past_succ,Function.iterate_succ_apply']
    change (∫⁻ x, H (past v a T n x,T^[n] x) ∂μ) = ∫⁻ x, R (past v a T n x,T^[n] x) ∂μ
    rw [ih hh,ih hr]
    have hμ : MeasurePreserving T μ μ := ⟨D.shift,D.stationary⟩
    refine lintegral_congr_ae ?_
    filter_upwards [(hμ.iterate n).quasiMeasurePreserving.ae
      (ae_of_ae_map D.observable.aemeasurable (replace_tail D))] with x hx
    exact hx (fun z ↦ F (extend (past v a T n x) z.1,z.2))
      (hf.comp ((extend_m measurable_const measurable_fst).prodMk measurable_snd))

end Reset

end Forecasts
end
