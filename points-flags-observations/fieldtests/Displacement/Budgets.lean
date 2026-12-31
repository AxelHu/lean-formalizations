import Displacement.Words

/-! # A common choice of the three lengths -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Displacement
open Paired Pullback Alignment Tempo Band
universe u

section Launch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B J N Δ Q : ℝ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c d h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}

lemma tail [MeasurableSpace E] [BorelSpace E] (h : Control m) (hz : Measurable z)
    (ht : 0 < τ) :
    Cheap (fun i e ↦ Most μ e (fun x ↦ ‖z x‖ ≤ base τ ^ i)) := by
  have hb := base_large ht
  obtain ⟨D,b,hD,hb₀,hb₁,hu⟩ := h.outside hz
    (inv_pos.mpr (zero_lt_one.trans hb)) (inv_lt_one_of_one_lt₀ hb)
  apply Cheap.of_rate hb₀ hb₁ D
  filter_upwards with i
  intro e he
  have hp := pow_le_one₀ hb₀.le hb₁.le (n := i)
  have hk : D*(b^i)^2 ≤ D*b^i :=
    mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right (by positivity) hp) hD.le
  simpa only [Most,not_le,inv_pow,inv_inv] using (hu i).1.trans (hk.trans he)

lemma Cheap.cost {b : ℝ} (hb : 0 < b) (hb' : b < 1) (C : ℝ) :
    Cheap (fun i e ↦ C*b^i ≤ e) := Cheap.of_rate hb hb' C (Eventually.of_forall fun _ _ ↦ id)

lemma Cheap.strengthen {P R : ℕ → ℝ → Prop} (h : Cheap P)
    (u : ∀ i : ℕ, 0 < i → ∀ e, P i e → R i e) : Cheap R := by
  obtain ⟨b,hb,hb',hu⟩ := h
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [hu,eventually_gt_atTop 0] with i hi hi'
  exact fun e he ↦ u i hi' e (hi e he)

lemma launch [Nontrivial E] (h : Control m) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hB : 1 ≤ B) : ∃ k : ℕ, 0 < k ∧
    Cheap (fun i e ↦ ∀ j L : ℕ, ∀ t : ℝ, e ≤ t^6 → ∀ F : Paired.Field E,
      1/(B*((2:ℝ)^τ)^i) ≤ ‖F‖ →
        Starts (word m (k*i)) (word m j) (word m L) F (((2:ℝ)^τ)^i) ((base τ)^i)
          B ((2:ℝ)^i) t) := by
  have hb := base_large ht
  have ha : 1/2 ≤ 1/(2:ℝ)^τ := by
    apply one_div_le_one_div_of_le (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (2:ℝ) by norm_num) ht'
  have hx := Real.one_lt_rpow (show 1 < (2:ℝ) by norm_num) ht
  obtain ⟨k,D,r₁,C,r₂,hk,_,hu,hu',_,hv,hv',hs⟩ :=
    h.nested (by norm_num) ha (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hx)
      (inv_pos.mpr (zero_lt_one.trans hb)) (inv_lt_one_of_one_lt₀ hb) hB
  refine ⟨k,hk,((Cheap.cost hu hu' D).and (Cheap.cost hv hv' C)).strengthen ?_⟩
  rintro i hi e ⟨he,he'⟩ j L t hh F hf
  obtain ⟨G,hg,hv⟩ := hs i hi (k*i) le_rfl F (by
    rw [div_pow,one_pow]
    exact le_trans (le_of_eq (by ring)) hf)
  have h₀ : Most (words p (k*i)) (t^6) (fun w ↦ w ∈ G) := hg.trans (he.trans hh)
  apply h₀.imp
  intro w hw
  obtain ⟨hw',_,_,hw''⟩ := hv w hw
  refine ⟨norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (norm_nonneg _)) hw'),?_⟩
  have h₁ := hw'' _ _ ((word m j).join (word m L))
  simpa only [Most,div_pow,one_pow,inv_pow,inv_inv] using h₁.trans (he'.trans hh)

end Launch

section Picture

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B J N Δ Q : ℝ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c d h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}

lemma pictures (h : Tags m D) : ∃ (L : ℕ) (K c : ℝ),
    0 < L ∧ 0 < K ∧ 0 < c ∧
      Cheap (fun i e ↦ Observation (word m (L*i)) D (1/(2:ℝ)^i) K c e) := by
  obtain ⟨L,K,c,M,b,hL,hK,hc,_,hb,hb',hf⟩ :=
    h (1/2) (by norm_num) (by norm_num)
  refine ⟨L,K,c,hL,hK,hc,Cheap.of_rate hb hb' M ?_⟩
  filter_upwards [eventually_gt_atTop 0] with i hi
  intro e he
  obtain ⟨R,g,u,σ,hσ,hu,hg,hr,hf'⟩ := hf i (L*i) hi le_rfl
  refine ⟨R,g,u,σ,hσ,hu,hg,hr,?_⟩
  intro x hx
  simpa only [div_pow,one_pow] using (hf' x hx).trans he

lemma modes (h : Ends m ((2:ℝ)^τ) 2) (L : ℕ) : ∃ j : ℕ, 0 < j ∧
    Cheap (fun i e ↦ ∀ t : ℝ, e ≤ t^6 → ∀ N : ℕ, 0 < N → (N:ℝ) ≤ (2:ℝ)^i →
      Frequencies (word m (j*i)) (word m (L*i)) (((2:ℝ)^τ)^i) N t) := by
  obtain ⟨j,H,C,hj,_,_,hu⟩ := h L
  refine ⟨j,hj,Cheap.of_rate (b := 1/2) (by norm_num) (by norm_num) C ?_⟩
  filter_upwards [hu] with i hi
  intro e he t ht N hn hn'
  obtain ⟨h₁,h₂⟩ := hi (L*i) le_rfl
  unfold Frequencies Most
  apply le_trans _ (h₁.trans (he.trans ht))
  exact measureReal_mono (fun w hw ↦ lt_of_not_ge fun h' ↦
    hw (h₂ w h' (j*i) le_rfl N hn hn'))

end Picture

end Displacement
end
