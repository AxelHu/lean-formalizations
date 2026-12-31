import Displacement.Motion
import Displacement.Sections

/-! # The order of observations and a common label -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Displacement
open Paired Pullback Alignment Tempo Band
universe u

section Target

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

def endTrial (m : Paired.Action p μ z n) (l : Paired.Action q μ z n) (o : Paired.Action r μ z n)
    (F : Paired.Field E) (Δ : ℝ) (w : W) (v : V) (a : Z) (x : Ω) :=
  trial (m.join (l.join o)) (w,(v,a)) F Δ (z x)

def Near (m : Paired.Action p μ z n) (l : Paired.Action q μ z n) (o : Paired.Action r μ z n)
    (F : Paired.Field E) (Δ Q N t : ℝ) :=
  Most ((p.prod (q.prod r)).prod μ) t (fun u ↦
    dist (endTrial m l o F Δ u.1.1 u.1.2.1 u.1.2.2 u.2) (z u.2) < radius Δ Q N)

def Far (m : Paired.Action p μ z n) (l : Paired.Action q μ z n) (o : Paired.Action r μ z n)
    (F : Paired.Field E) (Δ Q X N t : ℝ) (f : Z → E) :=
  Most p t fun w ↦ first m w F ≠ 0 ∧
    Most (r.prod μ) t fun ζ ↦
      Whole l (o.B ζ.1) X N (1/(2*N)) ∧
      Most q t fun v ↦
        Motion X N Δ Q (z ζ.2) (f ζ.1) (endTrial m l o F Δ w v ζ.1 ζ.2)
          (lengthLog l (o.B ζ.1) (first m w F) v)

/-- The probabilities below refer to affine blocks with their exact
independent laws. There is one finite tag function for every scale,
independent of the field to be tested and of the depth parameter. -/
def Tests (m : Paired.Action p μ z n) (l : Paired.Action q μ z n) (o : Paired.Action r μ z n)
    (d : ℕ) (Q X J B N K c t : ℝ) :=
  ∃ (R : ℕ) (g : Fin R → E) (b : Z → Fin R) (σ : Measure (Fin R)),
    IsProbabilityMeasure σ ∧ MeasurePreserving b r σ ∧ (∀ j, ‖g j‖ = 1) ∧
    Robust g σ d K c ∧ ∀ Δ : ℝ, 0 < Δ → ∀ F : Paired.Field E,
      (‖F‖ ≤ B/J → Near m l o F Δ Q N t) ∧
      (1/(B*X) ≤ ‖F‖ → ‖F‖ ≤ B → Far m l o F Δ Q X N t (g ∘ b))

def Timed (m : Paired.Action p μ z n) (l : Paired.Action q μ z n) (o : Paired.Action r μ z n)
    (Y Q t : ℝ) :=
  Most (p.prod (q.prod r)) (t^6) fun u ↦ Clock Y Q ‖(m.join (l.join o)).B u‖

def Starts (m : Paired.Action p μ z n) (l : Paired.Action q μ z n) (o : Paired.Action r μ z n)
    (F : Paired.Field E) (X Y B J t : ℝ) :=
  Most p (t^6) fun w ↦ first m w F ≠ 0 ∧
    Most (q.prod r) (t^6) fun u ↦
      Pullback.Range m (l.join o) F w u ((1/X)*(B*(1/X))) (1/J) Y

def Frequencies (l : Paired.Action q μ z n) (o : Paired.Action r μ z n) (X N t : ℝ) :=
  Most r (t^6) fun a ↦ Whole l (o.B a) X N (1/(2*N))

end Target

section Near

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

lemma near (ht : Allow t) (h : Scale X Y B J N) (hd : 0 < Δ) (hq : 0 < Q)
    (hc : Timed m l o Y Q t) (hy : Most μ (t^6) (fun x ↦ ‖z x‖ ≤ Y))
    (hf : ‖F‖ ≤ B/J) : Near m l o F Δ Q N t := by
  let g := m.join (l.join o)
  have hh : MeasurePreserving Prod.fst ((p.prod (q.prod r)).prod μ) (p.prod (q.prod r)) :=
    measurePreserving_fst
  have hp := Most.preimage hc hh
  have hu := hy.preimage g.law
  apply ((hp.and hu).relax ht.near_cost).imp
  rintro ⟨⟨w,v,a⟩,x⟩ ⟨he,hx⟩
  apply near_trial h hd hq he hf
  rw [act_at]
  exact hx

end Near

section Motion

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
    {f : Z → E}

lemma move (ht : Allow t) (h : Scale X Y B J N) (hd : 0 < Δ)
    (hq : 0 < Q) (hf : 1/(B*X) ≤ ‖F‖) (hu : ‖F‖ ≤ B)
    (hc : Most (q.prod r) (t^3) fun u ↦ Clock Y Q ‖(m.join (l.join o)).B (w,u)‖)
    (hr : Most (q.prod r) (t^6) fun u ↦
      Pullback.Range m (l.join o) F w u ((1/X)*(B*(1/X))) (1/J) Y)
    (he : Most (q.prod r) (t^6) fun u ↦
      nearLine (ray (l.join o) u (first m w F)) (f u.2) ≤ 3*(1/J))
    (hy : Most μ (t^6) fun x ↦ ‖z x‖ ≤ Y) :
    Most ((q.prod r).prod μ) (t*(t/2)) fun u ↦
      Motion X N Δ Q (z u.2) (f u.1.2) (endTrial m l o F Δ w u.1.1 u.1.2 u.2)
        (lengthLog l (o.B u.1.2) (first m w F) u.1.1) := by
  have hm : MeasurePreserving Prod.fst ((q.prod r).prod μ) (q.prod r) := measurePreserving_fst
  have hh := ((((hc.and hr).and he).preimage hm).and (hy.preimage (l.join o).law))
  apply (hh.relax ht.inner_cost).imp
  rintro ⟨⟨v,a⟩,x⟩ ⟨⟨⟨hv,hw⟩,hz⟩,hx⟩
  have hu' : ‖act (l.join o) (v,a) (z x)‖ ≤ Y := by rw [act_at];exact hx
  exact far_trial h hd hq hv hf hu hw hu' hz

lemma middle_motion (ht : Allow t)
    (ha : Most ((q.prod r).prod μ) (t*(t/2)) fun u ↦
      Motion X N Δ Q (z u.2) (f u.1.2) (endTrial m l o F Δ w u.1.1 u.1.2 u.2)
        (lengthLog l (o.B u.1.2) (first m w F) u.1.1))
    (hs : Frequencies l o X N t) :
    Most (r.prod μ) t fun ζ ↦
      Whole l (o.B ζ.1) X N (1/(2*N)) ∧
      Most q t fun v ↦
        Motion X N Δ Q (z ζ.2) (f ζ.1) (endTrial m l o F Δ w v ζ.1 ζ.2)
          (lengthLog l (o.B ζ.1) (first m w F) v) := by
  have hb := ha.preimage (middle_law q r μ)
  have hh := hb.split ht.pos (le_refl (t*(t/2)))
  have hf : MeasurePreserving Prod.fst (r.prod μ) r := measurePreserving_fst
  exact ((Most.preimage hs hf).and hh).relax (by rw [add_comm]; exact ht.outer_cost)

end Motion

section Tests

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
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {D : ℕ} {K : ℝ}

lemma far (ht : Allow t) (h : Scale X Y B J N) (hd : 0 < Δ) (hq : 0 < Q)
    (hc : Timed m l o Y Q t) (hy : Most μ (t^6) fun x ↦ ‖z x‖ ≤ Y)
    (hm : Starts m l o F X Y B J t) (hs : Frequencies l o X N t)
    (hl : Measurable l.B) (ho : Measurable o.B) {f : Z → E} (hg : Measurable f)
    (he : ∀ x : E, x ≠ 0 → r.real {a | 3*(1/J) < nearLine (ray o a x) (f a)} ≤ t^6)
    (hf : 1/(B*X) ≤ ‖F‖) (hu : ‖F‖ ≤ B) : Far m l o F Δ Q X N t f := by
  have h₀ := Most.split hc (pow_pos ht.pos 3) Allow.cut
  apply ((Most.and hm h₀).relax ht.head_cost).imp
  rintro w ⟨⟨hw,hv⟩,hc'⟩
  have h₁ := tag_joint hl ho hg hw (by positivity : 0 ≤ t^6) he
  exact ⟨hw,middle_motion ht (move ht h hd hq hf hu hc' hv h₁ hy) hs⟩

theorem tests (ht : Allow t) (h : Scale X Y B J N) (hq : 0 < Q)
    (hc : Timed m l o Y Q t) (hy : Most μ (t^6) fun x ↦ ‖z x‖ ≤ Y)
    (hm : ∀ F : Paired.Field E, 1/(B*X) ≤ ‖F‖ → Starts m l o F X Y B J t)
    (hs : Frequencies l o X N t) (hl : Measurable l.B) (ho : Measurable o.B)
    (he : Observation o D (1/J) K c (t^6)) :
    Tests m l o D Q X J B N K c t := by
  obtain ⟨R,g,b,σ,hi,hb,hg,hr,hu⟩ := he
  refine ⟨R,g,b,σ,hi,hb,hg,hr,?_⟩
  intro Δ hd F
  refine ⟨near ht h hd hq hc hy,fun hf hF ↦ ?_⟩
  have hf' : Measurable (g ∘ b) := (measurable_of_finite g).comp hb.measurable
  exact far ht h hd hq hc hy (hm F hf) hs hl ho hf' hu hf hF

end Tests

end Displacement
end
