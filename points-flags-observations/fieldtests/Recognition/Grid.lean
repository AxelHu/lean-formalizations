import Band.Endpoint
import Radial.Endpoint

/-! # Patches, lists and one-column tubes -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Grid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {φ : E ≃L[ℝ] Block d}
    {J : Type*} [MeasurableSpace J] {σ : Measure J}
    {c K : ℝ} {v : J → E}

def price (φ : E ≃L[ℝ] Block d) (K : ℝ) := K * ‖φ.symm.toContinuousLinearMap‖

omit [FiniteDimensional ℝ E] in
lemma price_nn (φ : E ≃L[ℝ] Block d) (hk : 0 ≤ K) : 0 ≤ price φ K :=
  mul_nonneg hk (norm_nonneg _)

lemma coordinate (φ : E ≃L[ℝ] Block d) (hk : 0 ≤ K) {u : Fin d → E}
    (h : Stable u K) : Directions.Dual (φ ∘ u) (price φ K) := by
  have hd : Module.finrank ℝ E = d := by
    rw [φ.toLinearEquiv.finrank_eq]
    change Module.finrank ℝ (Fin d → ℝ) = d
    simp
  obtain ⟨F,hf,hv⟩ := h.dual hd
  refine ⟨fun i ↦ (F i).comp φ.symm.toLinearEquiv.toLinearMap,?_,?_,?_⟩
  · intro i y
    change |F i (φ.symm y)| ≤ K * ‖φ.symm.toContinuousLinearMap‖ * ‖y‖
    rw [mul_assoc]
    exact (hf i _).trans (mul_le_mul_of_nonneg_left
      (φ.symm.toContinuousLinearMap.le_opNorm y) hk)
  · intro i
    change F i (φ.symm (φ (u i))) = 1
    simp only [φ.symm_apply_apply,hv,if_true]
  · intro i j hji
    change F j (φ.symm (φ (u i))) = 0
    simp only [φ.symm_apply_apply,hv,if_neg hji.ne]

theorem patches (φ : E ≃L[ℝ] Block d) (hk : 0 ≤ K) (h : Robust v σ d K c) :
    Radial.Patches (φ ∘ v) σ (price φ K) c := by
  obtain ⟨A,ha,hu⟩ := h
  exact ⟨A,ha,fun e he ↦ coordinate φ hk (hu e he)⟩

end Grid

section Light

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

def restrictList (g : Address d → J → Finset (Address d)) (a : J) :=
  fun c (_ : Fin 1) ↦ g c a

lemma accepted_iff (g : Address d → J → Finset (Address d)) (a : J) (x : Block d) :
    (0,x) ∈ Radial.accepted h t N (restrictList g a) ↔
      (a,x) ∈ Radial.accepted h t N g := Iff.rfl

omit [Nontrivial E] [IsProbabilityMeasure μ] in
theorem modes (hm : Measurable m.B) {T : Endo E} (hv : e ≠ 0) (hN : 0 < N)
    (h : Whole m T X N (1/(2*N:ℝ))) :
    Radial.Modes p (lengthLog m T e) (fun _ ↦ 1)
      X N (1/((((1:ℕ):ℝ)+1)*N)) := by
  refine ⟨measurable_const,length_meas hm T e,integrable_const _,fun _ ↦ zero_le_one,
    by positivity,?_⟩
  intro u hu hu'
  simpa only [one_mul,Nat.cast_one,one_add_one_eq_two] using h e hv u hu hu'

end Light

section Pulse

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {P : Radial.Plan} {θ : ℝ} {u : J → Block d}
    {g : Address d → J → Finset (Address d)}
    {f : Ω → J × Block d}

def Columns (P : Radial.Plan) (θ : ℝ) (u : J → Block d)
    (g : Address d → J → Finset (Address d)) :=
  ∀ c j, Narrow (Directions.middle 1) (u j) P.R (P.slices d θ) (P.M*P.R+1) (g c j)

theorem beam_cost (hp : P.Valid) (hn : Columns P θ u g) (h : Radial.Beam P μ u f) :
    μ.real (f ⁻¹' P.rule g) ≤ P.δ + P.charge d (Fintype.card J) θ := by
  obtain ⟨a,W,b,y,hp',hb,E,he,hw⟩ := h
  exact Radial.exceptional he (Radial.displaced hp' hp.band hp.count hp.endpt hp.radius hb hp.mesh
    (Nat.zero_lt_of_lt hp.refine) hp.coarse hp.shift (hp.lists d θ) hn (test := f) hw)

omit [Fintype J] in
theorem column {a : J} {x : Ω → Block d} (hp : P.Valid) (hn : Columns P θ u g)
    (h : Radial.Beam P μ (fun _ : Fin 1 ↦ u a) (fun y ↦ (0,x y))) :
    μ.real {y | (a,x y) ∈ P.rule g} ≤ P.δ + P.charge d 1 θ := by
  have hc : Columns P θ (fun _ : Fin 1 ↦ u a) (restrictList g a) := fun c _ ↦ hn c a
  have hx := beam_cost hp hc h
  rw [Fintype.card_fin] at hx
  exact hx

end Pulse

end Recognition
end
