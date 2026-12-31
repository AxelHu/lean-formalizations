import Wagers.Channel

/-! # Predictable updates with deterministic switches -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Path

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}

def proposal (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (M : (Y × A) × V → V) (x : Ω) (z : V) : ℕ → V
  | 0 => z
  | t+1 => M ((v (T^[t] x),a (T^[t] x)),proposal v a T M x z t)

section Algebra
omit [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace V]

lemma successor (x : Ω) (z : V) (t : ℕ) :
    proposal v a T M x z (t+1) = proposal v a T M (T x) (M ((v x,a x),z)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [proposal,ih,Function.iterate_succ_apply]
    rfl

def paid (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (M : (Y × A) × V → V) (G : ℕ → (Y × V) × A → ℝ) (t n : ℕ) (x : Ω) (z : V) :=
  mass (∑ j ∈ Finset.range n, G (t+j) ((v (T^[j] x),proposal v a T M x z j),a (T^[j] x)))

lemma start (t : ℕ) (x : Ω) (z : V) :
    paid v a T M G t 0 x z = 1 := by simp [paid,mass]

lemma advance (t n : ℕ) (x : Ω) (z : V) :
    paid v a T M G t (n+1) x z =
      mass (G t ((v x,z),a x)) * paid v a T M G (t+1) n (T x) (M ((v x,a x),z)) := by
  rw [paid,paid,mass_mul,Finset.sum_range_succ',add_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [successor,Function.iterate_succ_apply,show t+(j+1)=t+1+j by omega]

end Algebra

omit [IsProbabilityMeasure μ] in
lemma paid_m (D : Record μ v T a) (hm : Measurable M) (hg : ∀ j, Measurable (G j))
    (t n : ℕ) : Measurable (fun r : Ω × V ↦ paid v a T M G t n r.1 r.2) := by
  induction n generalizing t with
  | zero => simp only [start]; exact measurable_const
  | succ n ih =>
    have h₀ : Measurable (fun z : Ω × V ↦ (v z.1,a z.1)) :=
      (D.observable.prodMk D.letter).comp measurable_fst
    have h₁ : Measurable (fun z : Ω × V ↦ (v z.1,z.2)) :=
      (D.observable.comp measurable_fst).prodMk measurable_snd
    simp only [advance]
    exact ((hg t |>.comp (h₁.prodMk (D.letter.comp measurable_fst))).exp.ennreal_ofReal).mul
      ((ih (t+1)).comp ((D.shift.comp measurable_fst).prodMk (hm.comp (h₀.prodMk measurable_snd))))

end Path

section Budget

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A]

/-- The proposal can be any vector, with a single exceptional set of records.
At each time the score may change deterministically. -/
theorem budget (D : Record μ v T a) (hm : Measurable M)
    (hg : ∀ t, Measurable (G t)) (hb : ∀ t, Fair (posterior μ v a) (G t)) (t n : ℕ) :
    ∀ᵐ y ∂μ.map v, ∀ r, (∫⁻ x, paid v a T M G t n x r ∂posterior μ v id y) ≤ 1 := by
  induction n generalizing t with
  | zero => simp [start]
  | succ n ih =>
    have hp := D.pair_posterior measurable_id
    have hq := posterior_map (μ := μ) D.observable measurable_id (D.letter.prodMk D.shift)
    filter_upwards [Signal.recenter D (ih (t+1)),hp,hq,posterior_fibre μ D.observable]
      with y hy hp hq hf
    intro r
    let F := fun z : A × Ω ↦
      mass (G t ((y,r),z.1)) * paid v a T M G (t+1) n z.2 (M ((y,z.1),r))
    have hF : Measurable F := by
      have H := paid_m D hm hg (t+1) n
      have h : Measurable (fun z : A × Ω ↦ ((y,z.1),r)) := by fun_prop
      have k : Measurable (fun z : A × Ω ↦ ((y,r),z.1)) := by fun_prop
      exact ((hg t |>.comp k).exp.ennreal_ofReal).mul
        (H.comp (measurable_snd.prodMk (hm.comp h)))
    change _ = ((posterior μ v id).map (fun x ↦ (a x,T x))) y at hq
    rw [Kernel.map_apply _ (D.letter.prodMk D.shift)] at hq
    calc
      _ = ∫⁻ x, F (a x,T x) ∂posterior μ v id y := by
        apply lintegral_congr_ae
        filter_upwards [hf] with x hx
        simp only [advance, hx, F]
      _ = ∫⁻ z, F z ∂(posterior μ v id y).map (fun x ↦ (a x,T x)) :=
        (lintegral_map hF (D.letter.prodMk D.shift)).symm
      _ ≤ 1 := by
        rw [← hq]
        change (∫⁻ z, F z ∂posterior μ v (fun x ↦ (a x, id (T x))) y) ≤ 1
        rw [hp, Kernel.lintegral_compProd _ _ _ hF]
        refine le_trans (lintegral_mono_ae ?_) (hb t y r)
        filter_upwards [hy] with b h
        rw [Kernel.comap_apply]
        dsimp only [F]
        rw [lintegral_const_mul _ (show Measurable (fun x ↦ paid v a T M G (t+1) n x
          (M ((y,b),r))) from (paid_m D hm hg (t+1) n).comp
            (measurable_id.prodMk measurable_const))]
        exact mul_le_of_le_one_right' (h _)

end Budget

end Wagers
end
