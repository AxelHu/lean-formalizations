import Pullback.Motion
import Pullback.Escape

/-! # Nested exponential bounds before radial sampling -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Pullback
open Paired
universe u

section Nested

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q] {l : Paired.Action q μ z n}
    {w : W} {v : V} {F : Paired.Field E} {t a b c d β C : ℝ} [Nontrivial E]

theorem Control.nested (H : Control m)
    (ha : 0 < a) (hat : a ≤ t) (ht : t < 1) (hb : 0 < b) (hb' : b < 1)
    (hd : 1 ≤ d) :
    ∃ (A : ℕ) (D ρ C τ : ℝ),
      0 < A ∧ 0 < D ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 < τ ∧ τ < 1 ∧
      ∀ i : ℕ, 0 < i → ∀ k : ℕ, A*i ≤ k → ∀ F : Paired.Field E, (t^i)/d ≤ ‖F‖ →
      ∃ E₀ : Set (Fin k → W), (words p k).real E₀ᶜ ≤ D*ρ^i ∧ ∀ w ∈ E₀,
        (t^i)^2 * ‖(word m k).B w‖ < ‖first (word m k) w F‖ ∧
        ‖(word m k).A w‖ ≤ a^i ∧ ‖(word m k).trans w‖ ≤ (b^i)⁻¹ ∧
        ∀ (V : Type u) [MeasurableSpace V] (q : Measure V) [IsProbabilityMeasure q]
          (l : Paired.Action q μ z n),
          q.real {v | ¬Range (word m k) l F w v (t^i*(d*t^i)) (a^i) ((b^i)⁻¹)} ≤ C*τ^i := by
  obtain ⟨β,C,hβ,hc,hl⟩ := H.vectors
  obtain ⟨A,D,ρ,hA,hD,hρ,hρ',h⟩ := H.blocks t a b d ha hat ht hb hb' hd
  have ht₀ := ha.trans_le hat
  have hd₀ := zero_lt_one.trans_le hd
  refine ⟨A,D,ρ,C,t^β,hA,hD,hρ,hρ',hc,Real.rpow_pos_of_pos ht₀ _,
    Real.rpow_lt_one ht₀.le ht hβ,?_⟩
  intro i hi k hk F hf
  have hh : F ≠ 0 := norm_pos_iff.mp ((div_pos (pow_pos ht₀ _) hd₀).trans_le hf)
  refine ⟨(bad (word m k) F (d*t^i) (a^i) ((b^i)⁻¹))ᶜ,?_,?_⟩
  · rw [compl_compl]
    exact h i hi k hk F hh
  intro w hw
  have hm : (t^i)^2 ≤ d*t^i*‖F‖ := by
    rw [sq,mul_comm d,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hd₀).mp hf) (by positivity)
  have hx := absolute (m := m) (w := w) (a := a) (b := b) hm hw
  refine ⟨hx.1,hx.2.1,hx.2.2,?_⟩
  intro V _ q _ l
  rw [Real.rpow_pow_comm ht₀.le]
  exact second hl l (mul_pos hd₀ (pow_pos ht₀ i)) (pow_pos ht₀ i) hh hw

end Nested

section Tail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q] {l : Paired.Action q μ z n}
    {w : W} {v : V} {F : Paired.Field E} {t a b c d β C : ℝ}
    [MeasurableSpace E] [BorelSpace E] {s : ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma point_cost (hs : 0 < s) (hi : Integrable (weight z s) μ) (hb : 0 < b) :
    μ.real {x | b < ‖z x‖} ≤ (∫ x, weight z s x ∂μ) / b^s :=
  markov (fun x ↦ norm_nonneg (z x)) hs hb hi le_rfl

lemma Control.outside (H : Control m) (hz : Measurable z)
    (hb : 0 < b) (hb' : b < 1) :
    ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ r < 1 ∧
    ∀ i : ℕ, μ.real {x | (b^i)⁻¹ < ‖z x‖} ≤ D*(r^i)^2 ∧
    ∀ (V : Type u) [MeasurableSpace V] (q : Measure V) [IsProbabilityMeasure q]
      (l : Paired.Action q μ z n),
      μ.real {x | r^i < q.real {v | (b^i)⁻¹ < ‖act l v (z x)‖}} ≤ D*r^i := by
  obtain ⟨s,hs,_,hi⟩ := H.tail
  let I := ∫ x, weight z s x ∂μ
  let r := Real.sqrt (b^s)
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    have hu : r^2 = b^s := Real.sq_sqrt (by positivity)
    nlinarith [Real.rpow_lt_one hb.le hb' hs]
  refine ⟨I+1,r,by positivity,hr,hr',?_⟩
  intro i
  have h : μ.real {x | (b^i)⁻¹ < ‖z x‖} ≤ (I+1)*(r^i)^2 := by
    apply (point_cost hs hi (by positivity : 0 < (b^i)⁻¹)).trans
    rw [Real.inv_rpow (by positivity),div_inv_eq_mul,← Real.rpow_pow_comm hb.le,
      pow_right_comm r i,show r^2 = b^s from Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  refine ⟨h,?_⟩
  intro V _ q _ l
  have ht := l.law.comp (Measure.measurePreserving_swap (μ := μ) (ν := q))
  apply le_of_mul_le_mul_left _ (pow_pos hr i)
  rw [show r^i * ((I+1)*r^i) = (I+1)*(r^i)^2 by ring]
  refine le_trans ?_ h
  refine transfer ht (measurableSet_lt measurable_const hz.norm) (pow_pos hr i) ?_
  intro x hx
  have hh : r^i < q.real {v | (b^i)⁻¹ < ‖act l v (z x)‖} := hx
  simp_rw [act_at] at hh
  exact hh.le

end Tail

end Pullback
end
