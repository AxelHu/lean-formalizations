import Recognition.Fields
import Recognition.Words
import Recognition.Timing

/-! # A common observed event and its two laws -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Meter

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action (Pullback.words p b) μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] {R₀ : ℕ} {f : Segment A b l → Fin R₀}
    {U : Set (Fin R₀ × Block d)}
    {g : G → Atlas.Basis (Fin (d+1))}

def meter (L : A → G) (P : G) (k j : ℕ) (f : Segment A b l → Fin R₀)
    (s : (Fin (b*(l+j+k)) → A) × Block d) :=
  (f (((gather A b k j l).symm s.1).2.2), (position L s.1)⁻¹ • P⁻¹ • s.2)

lemma meter_m (hL : Measurable L) (hf : Measurable f) (P : G) (k j : ℕ) :
    Measurable (meter (d := d) L P k j f) := by
  have hm := (gather A b k j l).symm.measurable.comp
    (show Measurable (Prod.fst : (Fin (b*(l+j+k)) → A) × Block d → _) from measurable_fst)
  exact (hf.comp hm.snd.snd).prodMk (((measurable_position hL _).comp measurable_fst).inv.smul
    (measurable_const.smul measurable_snd))

def record (L : A → G) (R : G) (φ : E ≃L[ℝ] Block d) (z : Ω → E) (b k j l : ℕ)
    (s : (Segment A b k × Segment A b j × Segment A b l) × Ω) :=
  (gather A b k j l s.1,R • position L (gather A b k j l s.1) • φ (z s.2))

omit [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] in
lemma Realizes.matches (h : Realizes φ L m)
    (hf : ∀ y : E, φ (y + Δ • atPoint F y) = P⁻¹ • R • φ y)
    (f : Segment A b l → Fin R₀) (k j : ℕ) (U : Set (Fin R₀ × Block d)) :
    Matches φ f (word m k) (word m j) (word m l) F Δ U
      (record L R φ z b k j l ⁻¹' (meter L P k j f ⁻¹' U)) := by
  intro u w t x
  simp only [Set.mem_preimage,record,meter,MeasurableEquiv.symm_apply_apply,h.perturb hf]

end Meter

section Comparison

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action (Pullback.words p b) μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] {R₀ : ℕ} {f : Segment A b l → Fin R₀}
    {U : Set (Fin R₀ × Block d)}
    {g : G → Atlas.Basis (Fin (d+1))}

omit [MeasurableInv G] [FiniteDimensional ℝ E] in
lemma record_law (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v)) (R : G) (b k j l : ℕ) :
    MeasurePreserving (record L R φ z b k j l)
      (((segmentLaw p b k).prod ((segmentLaw p b j).prod (segmentLaw p b l))).prod μ)
      (LocalTest.Masked.row p G hv (b*(l+j+k)) R) :=
  (same_row hL hv he hz R (b*(l+j+k))).comp
    ((gather_law p b k j l).prod (MeasurePreserving.id μ))

def Comparison (g : G → Atlas.Basis (Fin (d+1))) (p : Measure A) [IsProbabilityMeasure p]
    (hv : Measurable v) (n : ℕ) (Δ X Y a r : ℝ) : Prop :=
  ∀ P : G, ∃ U : Set ((Fin n → A) × Block d), MeasurableSet U ∧ ∀ R : G,
    (rel (g P) (g R) ≤ Δ/Y → a ≤ (LocalTest.Masked.row p G hv n R).real U) ∧
    (Δ/X ≤ rel (g P) (g R) → rel (g P) (g R) ≤ Δ →
      (LocalTest.Masked.row p G hv n R).real U ≤ r)

theorem comparison (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v))
    (hl : Realizes φ L m) (hr : RelativeFields φ g B)
    (hd : 0 < Δ) (hx : 0 < X)
    (h : Decision φ (word m k) (word m j) (word m l) Δ X Y B a r) :
    Comparison g p hv (b*(l+j+k)) Δ X Y a r := by
  obtain ⟨N,f,U,hf,hu,h⟩ := h
  intro P
  refine ⟨meter L P k j f ⁻¹' U,(meter_m hL hf P k j) hu,?_⟩
  intro R
  have hd' := (meter_m hL hf P k j) hu
  have hp := record_law hL hv he hz R b k j l
  obtain ⟨F,hF,h₀,h₁,h₂⟩ := hr P R Δ X Y hd hx
  have hu' := h F _ (hp.measurable hd') (hl.matches hF f k j U)
  rw [hp.measureReal_preimage hd'.nullMeasurableSet] at hu'
  exact ⟨fun h ↦ hu'.1 (h₀ h),fun h h' ↦ hu'.2 (h₁ h) (h₂ h')⟩

end Comparison

section Scale

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action (Pullback.words p b) μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] {R₀ : ℕ} {f : Segment A b l → Fin R₀}
    {U : Set (Fin R₀ × Block d)}
    {g : G → Atlas.Basis (Fin (d+1))}

variable {τ γ : ℝ} {hv : Measurable v}

/-- In the original alphabet, C i letters suffice, independently
of the reference transform and the requested depth. -/
def UniformTest (g : G → Atlas.Basis (Fin (d+1))) (p : Measure A)
    [IsProbabilityMeasure p] (hv : Measurable v) (τ : ℝ) : Prop :=
  ∃ (C : ℕ) (a γ : ℝ), 0 < a ∧ a ≤ 1 ∧ 0 < γ ∧
    ∀ᶠ i : ℕ in atTop, ∀ Δ : ℝ, 0 < Δ →
      Comparison g p hv (C*i) Δ (Radial.grow τ i) ((2:ℝ)^i) a (7*Radial.tiny γ i)

theorem uniform_test (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v)) (hl : Realizes φ L m)
    (hr : RelativeFields φ g B) (h : Choices φ m B τ) : UniformTest g p hv τ := by
  obtain ⟨k,j,l,a,γ,ha,ha',hg,hs⟩ := h
  refine ⟨b*(l+j+k),a,γ,ha,ha',hg,?_⟩
  filter_upwards [hs] with i hi
  intro Δ hd
  rw [mul_assoc,add_mul,add_mul]
  exact comparison hL hv he hz hl hr hd (Radial.grow_pos ..) (hi Δ hd)

end Scale

section Depth

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action (Pullback.words p b) μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] {R₀ : ℕ} {f : Segment A b l → Fin R₀}
    {U : Set (Fin R₀ × Block d)}
    {g : G → Atlas.Basis (Fin (d+1))}

variable {τ γ : ℝ} {hv : Measurable v}

omit [MeasurableInv G] [MeasurableMul₂ G] in
theorem UniformTest.physical (h : UniformTest g p hv τ) (ht : 0 < τ) (L : A → G) :
    ∃ w : Window, w.C₁ = 0 ∧ w.B = 1 ∧ w.τ = τ ∧ ∀ T : Set A, Physical g p L T hv w := by
  obtain ⟨C,a,γ,ha,ha',hg,hs⟩ := h
  obtain ⟨i₀,h₀⟩ := eventually_atTop.1 hs
  let w : Window := ⟨a,γ,τ,1,7,0,C,i₀,ha,ha',hg,ht,by norm_num,by norm_num,
    le_rfl,Nat.cast_nonneg _⟩
  refine ⟨w,rfl,rfl,rfl,?_⟩
  intro T i hi J _ n _ P _
  have hc : C*i ≤ ⌈w.C₂*i⌉₊ := (Nat.cast_le (α := ℝ)).mp (by
    rw [Nat.cast_mul]
    exact Nat.le_ceil ((C:ℝ)*i))
  have he : (2:ℝ)^(-(τ*i))/(1*2^J) = ((2:ℝ)^J)⁻¹ / Radial.grow τ i := by
    rw [Real.rpow_neg (by norm_num),one_mul,Radial.grow,div_eq_mul_inv,div_eq_mul_inv,mul_comm]
  obtain ⟨U,hu,hf⟩ := h₀ i hi (((2:ℝ)^J)⁻¹) (by positivity) P
  refine ⟨C*i,hc,U,hu,?_,?_⟩
  · intro R _ hr
    apply (hf R).1
    change rel (g P) (g R) ≤ 1 / (2:ℝ)^(J+i) at hr
    simpa only [pow_add,mul_inv,div_eq_mul_inv,one_mul] using hr
  intro R _ hl hr
  apply (hf R).2
  · rw [← he]
    exact hl
  simpa only [w,one_div] using hr

end Depth

end Recognition
end
