import Displacement.Experiments

/-! # The ordered word, the clock and exponential budgets -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Displacement
open Paired Pullback Alignment Tempo Band
universe u

section Cheap

variable {P Q : ℕ → ℝ → Prop} {b : ℝ}

def Cheap (P : ℕ → ℝ → Prop) :=
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ i in atTop, ∀ t : ℝ, b^i ≤ t → P i t

lemma Cheap.of_rate (hb : 0 < b) (hb' : b < 1) (C : ℝ)
    (h : ∀ᶠ i : ℕ in atTop, ∀ t : ℝ, C*b^i ≤ t → P i t) : Cheap P := by
  obtain ⟨a,ha,h₁⟩ := exists_between hb'
  refine ⟨a,hb.trans ha,h₁,?_⟩
  filter_upwards [h,Band.absorb hb ha C] with i hi hh
  exact fun t ht ↦ hi t (hh.trans ht)

lemma Cheap.and (hp : Cheap P) (hq : Cheap Q) : Cheap (fun i t ↦ P i t ∧ Q i t) := by
  obtain ⟨a,ha,ha',hu⟩ := hp
  obtain ⟨b,hb,hb',hv⟩ := hq
  refine ⟨max a b,ha.trans_le (le_max_left ..),max_lt ha' hb',?_⟩
  filter_upwards [hu,hv] with i hi hj
  intro t ht
  exact ⟨hi t ((pow_le_pow_left₀ ha.le (le_max_left ..) i).trans ht),
    hj t ((pow_le_pow_left₀ hb.le (le_max_right ..) i).trans ht)⟩

theorem Cheap.assign (hp : Cheap P) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ᶠ i : ℕ in atTop, Allow (d^i) ∧ P i ((d^i)^6) := by
  obtain ⟨b,hb,hb',hu⟩ := hp
  let d := b^((6:ℝ)⁻¹)
  have hd : 0 < d := Real.rpow_pos_of_pos hb _
  have hd' : d < 1 := Real.rpow_lt_one hb.le hb' (by norm_num)
  have he : d^6 = b := by
    simpa [d] using (Real.rpow_inv_rpow hb.le (show (6:ℝ) ≠ 0 by norm_num))
  refine ⟨d,hd,hd',?_⟩
  filter_upwards [hu,(tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').eventually_le_const
    (show (0:ℝ) < 1/8 by norm_num)] with i hi hh
  exact ⟨⟨pow_pos hd _,hh⟩,hi _ (by rw [pow_right_comm d i 6,he])⟩

end Cheap

section Arrange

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

def collect (W : Type u) [MeasurableSpace W] (k j L : ℕ) :
    ((Fin k → W) × (Fin j → W) × (Fin L → W)) ≃ᵐ (Fin (L+j+k) → W) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (splice W L j)).trans (splice W (L+j) k)

lemma collect_law (p : Measure W) [IsProbabilityMeasure p] (k j L : ℕ) :
    MeasurePreserving (collect W k j L)
      ((words p k).prod ((words p j).prod (words p L))) (words p (L+j+k)) :=
  (splice_law p (L+j) k).comp ((MeasurePreserving.id _).prod (splice_law p L j))

lemma collect_B (m : Paired.Action p μ z n) (v : Fin k → W) (u : Fin j → W)
    (a : Fin L → W) :
    (word m (L+j+k)).B (collect W k j L (v,u,a)) =
      ((word m k).join ((word m j).join (word m L))).B (v,u,a) := by
  change (word m _).B (splice W _ _ (v,splice W _ _ (u,a))) = _
  rw [splice_B,splice_B]
  rfl

lemma collect_act (m : Paired.Action p μ z n) (v : Fin k → W) (u : Fin j → W)
    (a : Fin L → W) (y : E) :
    act (word m (L+j+k)) (collect W k j L (v,u,a)) y =
    act ((word m k).join ((word m j).join (word m L))) (v,u,a) y := by
  change act (word m _) (splice W _ _ (v,splice W _ _ (u,a))) y = _
  rw [act_join,act_join,act,splice_A,splice_A,splice_trans,splice_trans]
  simp only [act,ContinuousLinearMap.comp_apply,map_add,add_assoc]

lemma collect_trial (m : Paired.Action p μ z n) (v : Fin k → W) (u : Fin j → W)
    (a : Fin L → W) (x : Ω) (F : Paired.Field E) (Δ : ℝ) :
    trial (word m (L+j+k)) (collect W k j L (v,u,a)) F Δ (z x) =
    endTrial (word m k) (word m j) (word m L) F Δ v u a x := by
  rw [endTrial,exact_trial,exact_trial,collect_act,collect_B]

def base (τ : ℝ) := (2:ℝ)^(τ/4)

def predicted (drift : ℝ) (k j L i : ℕ) :=
  (2:ℝ)^tick drift (L*i+j*i+k*i)

lemma predicted_pos (drift : ℝ) (k j L i : ℕ) : 0 < predicted drift k j L i := by
  unfold predicted
  positivity

end Arrange

section Schedule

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

lemma base_large (ht : 0 < τ) : 1 < base τ :=
  Real.one_lt_rpow one_lt_two (by positivity)

lemma base_four (τ : ℝ) (i : ℕ) : ((2:ℝ)^τ)^i = (base τ ^ i)^4 := by
  rw [pow_right_comm,base,← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)) (τ/4) 4]
  rw [show (τ/4)*(↑(4:ℕ):ℝ) = τ by push_cast; ring]

lemma base_exp (τ : ℝ) (i : ℕ) : base τ ^ i = (2:ℝ)^((τ/2)*i/2) := by
  rw [base,← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]
  congr 1
  ring

lemma scheduled [Nontrivial E] (hp : Predict m drift) (ht : 0 < τ)
    (hk : 0 < k) (j L : ℕ) :
    Cheap (fun i e ↦ ∀ t : ℝ, e ≤ t^6 →
      Timed (word m (k*i)) (word m (j*i)) (word m (L*i)) ((base τ)^i)
        (predicted drift k j L i) t) := by
  obtain ⟨i₀,C,b,_,hb,hb',h⟩ := hp (τ/2) ((L+j+k:ℕ):ℝ) (by positivity) (by positivity)
  apply Cheap.of_rate hb hb' C
  filter_upwards [eventually_ge_atTop i₀] with i hi
  intro e he t hh
  have hl : i ≤ L*i+j*i+k*i := le_trans (Nat.le_mul_of_pos_left i hk) (Nat.le_add_left ..)
  have hl' : ((L*i+j*i+k*i : ℕ):ℝ) ≤ (↑(L+j+k:ℕ):ℝ)*i := by
    rw [← Nat.cast_mul,add_mul,add_mul]
  have hu : Most (words p (L*i+j*i+k*i)) (t^6)
      (fun w ↦ w ∉ miss (word m _) (tick drift (L*i+j*i+k*i)) (τ/2) i) := by
    simpa only [Most,not_not,Set.setOf_mem_eq] using
      (h i hi _ hl hl').trans (he.trans hh)
  apply (hu.preimage (collect_law p (k*i) (j*i) (L*i))).imp
  rintro ⟨w,v,a⟩ hw
  have hx := units (inverse_positive (word m _) (collect W (k*i) (j*i) (L*i) (w,v,a)))
    (j := tick drift (L*i+j*i+k*i)) (t := (τ/2)*i/2) (le_of_not_gt hw)
  rw [collect_B,← base_exp] at hx
  exact ⟨hx.1,hx.2⟩

end Schedule

end Displacement
end
