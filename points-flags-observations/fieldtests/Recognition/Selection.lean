import Recognition.Beam

/-! # Separation of small and large affine errors -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Choose

variable {J : Type*} [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
    {σ : Measure J} [IsProbabilityMeasure σ] {d : ℕ} [NeZero d]
    {P : Radial.Plan} {u : J → Block d} {c θ : ℝ} {η : Measure (Block d)} [IsProbabilityMeasure η]

theorem choose (hp : P.Valid) (ht : 0 < θ) (hu : θ ≤ 1/4)
    (hdef : Deficit η θ P.N) (hb : 0 ≤ c) (hB : Radial.Patches u σ P.M c) :
    ∃ g : Address d → J → Finset (Address d),
      Columns P θ u g ∧ MeasurableSet (P.rule g) ∧
      c*θ/d ≤ (σ.prod η).real (capture (atom (FirstCut.index (P.r*P.N))
        (FirstCut.index P.r)) g) := by
  obtain ⟨B,hσ,hd⟩ := hB
  obtain ⟨g,hg,_,hl⟩ := hdef.lists ht hu hp.refine hp.tube hp.dual hb B hσ hd hp.mesh
  exact ⟨g,hg,Radial.accepted_m,(div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos d))).mpr hl⟩

end Choose

section Reject

open Displacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B Δ Q : ℝ} {N R : ℕ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c M h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {d : ℕ} {φ : E ≃L[ℝ] Block d} {J : Type*}
    {g : Address d → J → Finset (Address d)} {a₀ : J} {u : J → Block d}
    {τ₀ δ : ℝ}
    [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
    {f : J → E} {b : Z → J} {η : Measure (Block d)} {σ : Measure J}
    {T : Set ((W × V × Z) × Ω)}

omit [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] in
theorem rejected (hφ : Short φ) (hm : Measurable l.B) (hx : 1 ≤ X)
    (hp : (Radial.tuning X N 1 M (radius Δ Q N) δ).Valid)
    (hl : Columns (Radial.tuning X N 1 M (radius Δ Q N) δ) θ (φ ∘ f) g)
    (h : Far m l o F Δ Q X N δ (f ∘ b)) (ht : MeasurableSet T)
    (ho : Outcome φ b m l o F Δ N Q g T) :
    ((p.prod (q.prod r)).prod μ).real T ≤
      δ + (δ + (δ + (Radial.tuning X N 1 M (radius Δ Q N) δ).charge d 1 θ)) := by
  have hd : 0 ≤ δ := hp.errors
  have hu : 0 ≤ δ + (Radial.tuning X N 1 M (radius Δ Q N) δ).charge d 1 θ :=
    add_nonneg hd (hp.nonneg d 1 θ)
  unfold Far at h
  apply twice (p := p) (q := q) (r := r) (μ := μ) (T := T) ht hu hd h
  rintro w hw a x ⟨hc,hv⟩
  have he : {v | ((w,v,a),x) ∈ T} =
      {v | (b a,φ (endTrial m l o F Δ w v a x)) ∈ Radial.accepted (radius Δ Q N) 1 N g} :=
    Set.ext (fun v ↦ ho w v a x)
  rw [he]
  exact beam_bound (m := l) (e := first m w F) (u := fun v ↦ endTrial m l o F Δ w v a x)
    (T := o.B a) (y := z x) (a₀ := b a) (f := f) (θ := θ) (X := X) (Δ := Δ) (Q := Q)
    (N := N) (M := M) (δ := δ) (g := g) hφ hm hx hp hl hw hc hv

end Reject

section Decide

open Displacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B Δ Q : ℝ} {N R : ℕ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c M h : ℝ}
    {i k j L A : ℕ} {D : ℕ} {s τ K drift : ℝ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {d : ℕ} {φ : E ≃L[ℝ] Block d} {J : Type*}
    {g : Address d → J → Finset (Address d)} {a₀ : J} {u : J → Block d}
    {τ₀ δ : ℝ}
    [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
    {f : J → E} {b : Z → J} {η : Measure (Block d)} {σ : Measure J}
    {T : Set ((W × V × Z) × Ω)}
    [NeZero d] [IsProbabilityMeasure η] {U : Set (J × Block d)}
    {a' b' : ℝ}

def Matches (φ : E ≃L[ℝ] Block d) (b : Z → J) (m : Paired.Action p μ z n)
    (l : Paired.Action q μ z n) (o : Paired.Action r μ z n) (F : Paired.Field E)
    (Δ : ℝ) (U : Set (J × Block d)) (T : Set ((W × V × Z) × Ω)) :=
  ∀ w v a x, ((w,v,a),x) ∈ T ↔ (b a,φ (endTrial m l o F Δ w v a x)) ∈ U

/-- The entire decision can be made from one label and one point.
T allows any equivalent implementation on the product space. -/
def Decision (φ : E ≃L[ℝ] Block d) (m : Paired.Action p μ z n)
    (l : Paired.Action q μ z n) (o : Paired.Action r μ z n)
    (Δ X Y B a' b' : ℝ) :=
  ∃ (R : ℕ) (b : Z → Fin R) (U : Set (Fin R × Block d)),
    Measurable b ∧ MeasurableSet U ∧ ∀ (F : Paired.Field E) (T : Set ((W × V × Z) × Ω)),
    MeasurableSet T → Matches φ b m l o F Δ U T →
    (‖F‖ ≤ B/Y → a' ≤ ((p.prod (q.prod r)).prod μ).real T) ∧
    (1/(B*X) ≤ ‖F‖ → ‖F‖ ≤ B → ((p.prod (q.prod r)).prod μ).real T ≤ b')

theorem decide_at (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ η)
    (hm : Measurable l.B) (hx : 1 ≤ X)
    (ht : 0 < θ) (hu : θ ≤ 1/4) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (hd : 0 < Δ) (hdef : Deficit η θ N)
    (hs : Tests m l o d Q X Y B N K c δ)
    (hp : (Radial.tuning X N 1 (price φ K) (radius Δ Q N) δ).Valid)
    (ha : a' ≤ c*θ/d-δ)
    (hb : δ + (δ + (δ + (Radial.tuning X N 1 (price φ K) (radius Δ Q N) δ).charge d 1 θ)) ≤ b') :
    Decision φ m l o Δ X Y B a' b' := by
  obtain ⟨R,f,b,σ,hσ,hf,_,hr,he⟩ := hs
  haveI := hσ
  have hp' := patches φ hk hr
  obtain ⟨g,hg,hm',hg'⟩ := choose (P := Radial.tuning X N 1 (price φ K) (radius Δ Q N) δ)
    (u := φ ∘ f) hp ht hu hdef hc hp'
  refine ⟨R,b,_,hf.measurable,hm',?_⟩
  intro F T hT hU
  have ho : Outcome φ b m l o F Δ N Q g T := hU
  obtain ⟨h₀,h₁⟩ := he Δ hd F
  constructor
  · intro h
    have hn := captured (m := m) (l := l) (o := o) (N := N) hφ hz hf (h₀ h) ho
    exact ha.trans (sub_le_iff_le_add'.mpr (hg'.trans hn))
  intro h h'
  exact (rejected (X := X) (M := price φ K) (θ := θ) (f := f)
    (N := N) (l := l) hφ hm hx hp hg (h₁ h h') hT ho).trans hb

end Decide

end Recognition
end
