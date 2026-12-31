import Alignment.Patches
import Alignment.Angles

/-! # A measurable observed direction from the same finite test -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Alignment
open Paired Pullback
universe u

section Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v u : Fin d → E} {M t ε : ℝ} {x y : E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {f : W → E} {U : Finset E} {b : ℝ} {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype J] {g : J → E} {j : W → J} {σ : Measure J} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSingletonClass J]
    [Nontrivial E] [IsProbabilityMeasure p] in
lemma label_choice [Nonempty J] (hm : Measurable f) (h : ∀ w, ∃ j, dist (f w) (g j) ≤ ε) :
    ∃ j : W → J, Measurable j ∧ ∀ w, dist (f w) (g (j w)) ≤ ε := by
  obtain ⟨a,ha⟩ := exists_surjective_nat J
  let P (w) (k : ℕ) := dist (f w) (g (a k)) ≤ ε
  have hh (w) : ∃ k, P w k := by
    obtain ⟨j,hj⟩ := h w
    obtain ⟨k,rfl⟩ := ha j
    exact ⟨k,hj⟩
  have hi (k) : MeasurableSet {w | P w k} :=
    measurableSet_le ((continuous_id.dist continuous_const).measurable.comp hm) measurable_const
  exact ⟨fun w ↦ a (Nat.find (hh w)),(measurable_of_countable a).comp (measurable_find hh hi),
    fun w ↦ Nat.find_spec (hh w)⟩

omit [IsProbabilityMeasure p] in
theorem mesh (hm : Measurable f) (hn : ∀ w, ‖f w‖ = 1) (he : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → E) (j : W → Fin m),
      (∀ i, ‖g i‖ = 1) ∧ Measurable j ∧ ∀ w, dist (f w) (g (j w)) ≤ ε := by
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨s,hs,hf,h⟩ := (isCompact_sphere (0:E) 1).finite_cover_balls he
  letI := hf.fintype
  let e := Fintype.equivFin s
  let v (i : Fin (Fintype.card s)) := (e.symm i).val
  have hv i : ‖v i‖ = 1 := by simpa [v] using hs (e.symm i).property
  have hw (x : E) (hx : ‖x‖ = 1) : ∃ i, dist x (v i) ≤ ε := by
    obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (h (show x ∈ Metric.sphere 0 1 by simp [hx]))
    exact ⟨e ⟨y,hy⟩,by simpa [v] using (Metric.mem_ball.mp hh).le⟩
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  obtain ⟨i,_⟩ := hw x.val x.property
  letI : Nonempty (Fin (Fintype.card s)) := ⟨i⟩
  obtain ⟨j,hj,hg⟩ := label_choice (g := v) hm (fun w ↦ hw _ (hn w))
  exact ⟨_,v,j,hv,hj,hg⟩

end Mesh

section Large

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D C β b : ℝ} {k : ℕ} {A d : ℕ} {M : ℝ}

omit [Nontrivial E] [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma ray_unit (m : Paired.Action p μ z n) (w : W) (hx : x ≠ 0) : ‖ray m w x‖ = 1 := by
  apply axis_unit
  intro he
  exact hx (by rw [← m.left w x,he,map_zero])

omit [Nontrivial E] [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma ray_meas [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)]
    [BorelSpace (Endo E)] (hm : Measurable m.B) (x : E) :
    Measurable (fun w ↦ ray m w x) := by
  letI := FiniteDimensional.proper ℝ E
  have hc : Continuous (fun T : Endo E ↦ T x) := by fun_prop
  have hv := hc.measurable.comp hm
  exact hv.norm.inv.smul hv

omit [Nontrivial E] in
theorem Estimates.patches (h : Estimates m t A M b) (ht : 0 < t)
    (hd : d ≤ Module.finrank ℝ E) :
    ∃ (k₀ : ℕ) (K ε c : ℝ), 0 < K ∧ 0 < ε ∧ 0 < c ∧
      ∀ k, k₀ ≤ k → ∀ y, ‖y‖ = 1 →
      ∀ (J : Type) [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
        (σ : Measure J) (j : (Fin k → W) → J) (g : J → E),
        MeasurePreserving j (words p k) σ →
        (∀ w, dist (ray (word m k) w y) (g (j w)) ≤ ε) →
        Robust g σ d K c := by
  have hp := h.pos
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (show 0 < (1/2)/M by positivity) h.decay
  obtain ⟨R,ε,c,hR,he,hc,hm,hv⟩ := centres.{u} (pow_pos ht i) hd
  refine ⟨A*i,2*R,ε,c,by positivity,he,hc,?_⟩
  intro k hk y hy J _ _ _ σ j g hj hg
  have hu : Cloud (words p k) (fun w ↦ ray (word m k) w y) (t^i) := by
    refine ⟨fun w ↦ ray_unit _ _ (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)),?_⟩
    intro x hx
    exact (h.avoid i k hk x y hx hy).trans ((lt_div_iff₀' hp).mp hi).le
  exact hv.patches hR hm hu hj hg

end Large

section Labels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {A d i k : ℕ} {M b : ℝ}

omit [InnerProductSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] [FiniteDimensional ℝ E] in
lemma rounded (x y z : E) (h : nearLine x y ≤ 2*t) (hy : dist y z ≤ t) :
    nearLine x z ≤ 3*t := by
  rw [nearLine,min_le_iff] at h ⊢
  rw [dist_eq_norm] at hy
  rcases h with ha | ha
  · left
    linarith [norm_sub_le_norm_sub_add_norm_sub x y z]
  right
  have he := norm_sub_le (x+y) (y-z)
  rw [show x+y-(y-z) = x+z by abel] at he
  linarith

def Observation (m : Paired.Action p μ z n) (d : ℕ) (ε K c e : ℝ) :=
  ∃ (N : ℕ) (v : Fin N → E) (j : W → Fin N) (σ : Measure (Fin N)),
    IsProbabilityMeasure σ ∧ MeasurePreserving j p σ ∧ (∀ a, ‖v a‖ = 1) ∧
    Robust v σ d K c ∧
    ∀ x : E, x ≠ 0 → p.real {w | 3*ε < nearLine (ray m w x) (v (j w))} ≤ e

theorem Estimates.observations (h : Estimates m t A M b) (ht : 0 < t)
    (hm : Coeff m s) (hs : 0 < s) (hd : d ≤ Module.finrank ℝ E) :
    ∃ (L : ℕ) (K c : ℝ), 0 < L ∧ 0 < K ∧ 0 < c ∧
      ∀ i k : ℕ, 0 < i → L*i ≤ k →
        Observation (word m k) d (t^i) K c (M*b^i) := by
  obtain ⟨k₀,K,ε,c,hK,he,hc,hp⟩ := h.patches ht hd
  obtain ⟨y⟩ : Nonempty (UnitProbe E) := have_probe
  have hy := norm_ne_zero_iff.mp (y.property.trans_ne one_ne_zero)
  refine ⟨A+k₀,K,c,Nat.add_pos_left h.mult _,hK,hc,?_⟩
  intro i k hi hk
  rw [add_mul] at hk
  have hu : k₀ ≤ k := (Nat.le_mul_of_pos_right k₀ hi).trans (by omega)
  let f (w) := ray (word m k) w y.val
  have hn (w) : ‖f w‖ = 1 := ray_unit _ _ hy
  obtain ⟨N,v,j,hv,hj,hf⟩ := mesh (ray_meas (word_coeff hm hs k).mB y.val) hn
    (lt_min he (pow_pos ht i))
  let σ := (words p k).map j
  have hσ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map hj.aemeasurable
  have hq : MeasurePreserving j (words p k) σ := ⟨hj,rfl⟩
  refine ⟨N,v,j,σ,hσ,hq,hv,hp k hu y.val y.property _ σ j v hq
    (fun w ↦ (le_min_iff.mp (hf w)).1),?_⟩
  intro x hx
  refine le_trans (measureReal_mono ?_) (h.couple i k (by omega) x y.val hx hy)
  intro w hw
  exact lt_of_not_ge fun he' ↦ not_lt_of_ge
    (rounded _ _ _ he' (le_min_iff.mp (hf w)).2) hw

end Labels

section Combined

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

def Tags (m : Paired.Action p μ z n) (d : ℕ) :=
  ∀ t : ℝ, 0 < t → t < 1 →
    ∃ (L : ℕ) (K c M b : ℝ),
    0 < L ∧ 0 < K ∧ 0 < c ∧ 0 < M ∧ 0 < b ∧ b < 1 ∧
    ∀ i k : ℕ, 0 < i → L*i ≤ k → Observation (word m k) d (t^i) K c (M*b^i)

theorem tags_of_rates {α r D : ℝ} {d : ℕ}
    (hc : Control m) (hr : Rates m α r D) (hm : Coeff m s) (hs : 0 < s)
    (hd : d ≤ Module.finrank ℝ E) : Tags m d := by
  obtain ⟨β,C,hβ,hC,hl⟩ := hc.vectors
  intro t ht ht'
  obtain ⟨A,M,b,h⟩ := hr.estimates hl hβ hC ht ht'
  obtain ⟨L,K,c,hL,hK,hc,hj⟩ := h.observations ht hm hs hd
  exact ⟨L,K,c,M,b,hL,hK,hc,h.pos,h.rate,h.decay,hj⟩

omit [IsProbabilityMeasure q] in
theorem observed {J : Type*} [Fintype J] [DecidableEq J] {e : Module.Basis J ℝ E}
    (base : Paired.Action q μ z n) (hf : full e q base.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, base.A w c+base.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hd : 1 < Module.finrank ℝ E)
    (hm : Coeff m s) (hs : 0 < s)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) < 0)
    {g : ℝ} (hg : 0 < g)
    (h : ∀ v : E, ‖v‖ = 1 → (∫ w, gain m v w ∂p) ≤ -g) :
    Control m ∧ Tags m (Module.finrank ℝ E) ∧ ∃ α r D, Rates m α r D := by
  have hc := Pullback.criterion base hf hnf hz hn hu hd hm hs ha hg h
  obtain ⟨α,r,D,hr⟩ := rates hm hs hd hg h
  exact ⟨hc,tags_of_rates hc hr hm hs le_rfl,α,r,D,hr⟩

end Combined

end Alignment
end
