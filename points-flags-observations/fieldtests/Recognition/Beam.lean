import Recognition.Grid
import Displacement.Endpoint

/-! # Uniform robust directions and nested exceptional sets -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Shadow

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
    [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {d : ℕ} {φ : E ≃L[ℝ] Block d} {J : Type*}
    {g : Address d → J → Finset (Address d)} {a₀ : J} {u : J → Block d}
    {τ₀ δ : ℝ}

def Short (φ : E ≃L[ℝ] Block d) := ∀ u : E, ‖φ u‖ ≤ ‖u‖

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Short.dist_le (h : Short φ) (x y : E) : dist (φ x) (φ y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  apply h

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma shade (hφ : Short φ) {y a x : E} (hr : 0 < radius Δ Q N)
    (h : Motion X N Δ Q y a x t) :
    Radial.Motion (fun _ : Fin 1 ↦ φ a) (radius Δ Q N) 1 3 (X^2) (N/X^5) N
      (φ y) (Real.log (Q/N)) t 0 (φ x) := by
  obtain ⟨h₁,s,hs,ht,h₂⟩ := h
  rw [Radial.Motion,one_mul]
  refine ⟨(add_le_add le_rfl (hφ.dist_le _ _)).trans h₁,s,hs,ht,?_⟩
  rw [← map_smul,← map_add]
  linarith only [(hφ.dist_le _ _).trans h₂,hr]

end Shadow

section Beam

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
    [Nontrivial E] {d : ℕ} {φ : E ≃L[ℝ] Block d} {J : Type*}
    {g : Address d → J → Finset (Address d)} {a₀ : J} {u : J → Block d}
    {τ₀ δ : ℝ}

omit [Nontrivial E] [IsProbabilityMeasure μ] in
theorem beam (hφ : Short φ) (hm : Measurable m.B)
    (hr : 0 < radius Δ Q N) (hn : 0 < N) (hx : 1 ≤ X)
    {a : E} {T : Endo E} (hv : e ≠ 0) (h : Whole m T X N (1/(2*N:ℝ)))
    {u : W → E}
    (hg : Most p δ fun w ↦ Motion X N Δ Q y a (u w) (lengthLog m T e w)) :
    Radial.Beam (Radial.tuning X N 1 M (radius Δ Q N) δ) p
      (fun _ : Fin 1 ↦ φ a) (fun w ↦ (0,φ (u w))) := by
  refine ⟨lengthLog m T e,fun _ _ ↦ 1,Real.log (Q/N),φ y,fun _ ↦ modes hm hv hn h,?_,
    {w | Motion X N Δ Q y a (u w) (lengthLog m T e w)},hg,?_⟩
  · simpa [Radial.tuning] using hx
  intro w hw
  exact ⟨le_rfl,shade hφ hr hw⟩

omit [Nontrivial E] [IsProbabilityMeasure μ] in
theorem beam_bound (hφ : Short φ) (hm : Measurable m.B) (hx : 1 ≤ X)
    {f : J → E}
    (hp : (Radial.tuning X N 1 M (radius Δ Q N) δ).Valid)
    (hl : Columns (Radial.tuning X N 1 M (radius Δ Q N) δ) θ (φ ∘ f) g)
    {T : Endo E} (hv : e ≠ 0) (h : Whole m T X N (1/(2*N:ℝ)))
    {u : W → E}
    (hg : Most p δ fun w ↦ Motion X N Δ Q y (f a₀) (u w) (lengthLog m T e w)) :
    p.real {w | (a₀,φ (u w)) ∈ Radial.accepted (radius Δ Q N) 1 N g} ≤
      δ + (Radial.tuning X N 1 M (radius Δ Q N) δ).charge d 1 θ :=
  by
  have hr : 0 < radius Δ Q N := hp.mesh
  have hN : 0 < N := Nat.zero_lt_of_lt hp.refine
  have hb := beam (M := M) (N := N) (Δ := Δ) (Q := Q) (m := m) (X := X)
    (a := f a₀) (T := T) (e := e) (y := y) (u := u) (δ := δ) hφ hm hr hN hx hv h hg
  exact column (P := Radial.tuning X N 1 M (radius Δ Q N) δ)
    (a := a₀) (x := fun w ↦ φ (u w)) (u := φ ∘ f) (g := g) (θ := θ) hp hl hb

end Beam

section Accept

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

lemma discard {S U : Set Ω} {H : Ω → Prop}
    (h : Most μ δ H) (hu : ∀ x, H x → x ∈ S → x ∈ U) :
    μ.real S ≤ δ + μ.real U :=
  Radial.exceptional (E := {x | H x}) (T := S) (μ := μ) h
    (measureReal_mono (fun x hx ↦ hu x hx.1 hx.2))

def Outcome (φ : E ≃L[ℝ] Block d) (b : Z → J) (m : Paired.Action p μ z n)
    (l : Paired.Action q μ z n) (o : Paired.Action r μ z n) (F : Paired.Field E)
    (Δ : ℝ) (N : ℕ) (Q : ℝ) (g : Address d → J → Finset (Address d)) (T : Set ((W × V × Z) × Ω)) :=
  ∀ w v a x, ((w,v,a),x) ∈ T ↔
    (b a,φ (endTrial m l o F Δ w v a x)) ∈ Radial.accepted (radius Δ Q N) 1 N g

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma captured (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ η)
    (hb : MeasurePreserving b r σ) (h : Near m l o F Δ Q N δ)
    (ho : Outcome φ b m l o F Δ N Q g T) :
    (σ.prod η).real (capture (atom (FirstCut.index (radius Δ Q N*N))
        (FirstCut.index (radius Δ Q N))) g) ≤
      δ + ((p.prod (q.prod r)).prod μ).real T := by
  have hp := (hb.prod hz).comp (fresh_law p q r μ)
  rw [← hp.measureReal_preimage (capture_m (atom_m (index_m _) (index_m _)) g).nullMeasurableSet]
  apply discard (μ := (p.prod (q.prod r)).prod μ) (U := T) h
  rintro ⟨⟨w,v,a⟩,x⟩ he hx
  apply (ho w v a x).mpr
  apply Radial.accepted_of_near (D := 1) (r := radius Δ Q N) (N := N) (g := g)
    (j := b a) (y := φ (z x)) hx
  rw [one_mul]
  exact (hφ.dist_le _ _).trans_lt he

end Accept

section Conditional

open Displacement

variable {W V Z Ω : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Z]
    [MeasurableSpace Ω] {p : Measure W} [IsProbabilityMeasure p] {q : Measure V}
    [IsProbabilityMeasure q] {r : Measure Z} [IsProbabilityMeasure r]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : W → Prop} {H : W → Z × Ω → Prop}
    {T : Set ((W × V × Z) × Ω)} {b δ : ℝ}

lemma twice (ht : MeasurableSet T) (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hp : Most p δ fun w ↦ P w ∧ Most (r.prod μ) δ (H w))
    (hs : ∀ w, P w → ∀ a x, H w (a,x) → q.real {v | ((w,v,a),x) ∈ T} ≤ b) :
    ((p.prod (q.prod r)).prod μ).real T ≤ δ + (δ + b) := by
  have he := expose_law p q r μ
  rw [← he.measureReal_preimage ht.nullMeasurableSet]
  apply Radial.sections (he.measurable ht)
    (G := {w | P w ∧ Most (r.prod μ) δ (H w)}) hp (add_nonneg hd hb)
  intro w hw
  have hm : Measurable (Prod.mk w : (Z × Ω) × V → W × (Z × Ω) × V) :=
    measurable_const.prodMk measurable_id
  apply Radial.sections (hm (he.measurable ht))
    (G := {a | H w a}) hw.2 hb
  rintro ⟨a,x⟩ hg
  exact hs w hw.1 a x hg

end Conditional

end Recognition
end
