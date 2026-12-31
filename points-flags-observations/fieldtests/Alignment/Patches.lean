import Alignment.Frames

/-! # Uniformly heavy patches for every fine tagging -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Alignment
open Paired Pullback
universe u

section Heavy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v u : Fin d → E} {M t ε : ℝ} {x y : E}
    {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {f : W → E} {U : Finset E} {b : ℝ}

lemma transverse (hx : ‖x‖ = 1) {z : E} (hy : dist z y ≤ ε) (he : ε ≤ t)
    (h : 2*t < |inner ℝ x z|) : t ≤ |inner ℝ x y| := by
  have h₁ := abs_real_inner_le_norm x (z-y)
  rw [hx,one_mul,← dist_eq_norm,inner_sub_right] at h₁
  linarith [abs_sub_abs_le_abs_sub (inner ℝ x z) (inner ℝ x y)]

def thick (p : Measure W) (f : W → E) (ε b : ℝ) (y : E) :=
  b ≤ p.real {w | dist (f w) y ≤ ε}

lemma heavy (hx : ‖x‖ = 1) (he : ε ≤ t)
    (hu : ∀ w, ∃ y ∈ U, dist (f w) y ≤ ε) (hn : ∀ y ∈ U, ‖y‖ = 1)
    (hb : 0 < b) (hU : U.card * b ≤ (1:ℝ)/4)
    (hp : p.real {w | |inner ℝ x (f w)| ≤ 2*t} ≤ 1/2) :
    ∃ y, thick p f ε b y ∧ ‖y‖ = 1 ∧ t ≤ |inner ℝ x y| := by
  by_contra! h
  let T := {w | |inner ℝ x (f w)| ≤ 2*t}
  let S (y : E) := {w | w ∉ T ∧ dist (f w) y ≤ ε}
  have hs (y) (hy : y ∈ U) : p.real (S y) ≤ b := by
    by_cases hk : (S y).Nonempty
    · obtain ⟨w,hw⟩ := hk
      have ht := transverse hx hw.2 he (lt_of_not_ge hw.1)
      have ho : ¬thick p f ε b y := fun hz ↦ (h y hz (hn _ hy)).not_ge ht
      exact (measureReal_mono (fun _ h ↦ h.2 : S y ⊆ {w | dist (f w) y ≤ ε})).trans
        (le_of_not_ge ho)
    · rw [Set.not_nonempty_iff_eq_empty.mp hk,measureReal_empty]
      exact hb.le
  have ht : Set.univ ⊆ T ∪ ⋃ y ∈ U, S y := by
    intro w _
    by_cases hw : w ∈ T
    · exact Or.inl hw
    obtain ⟨y,hy,hz⟩ := hu w
    exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,hw,hz⟩)
  have hh : p.real (⋃ y ∈ U, S y) ≤ 1/4 := by
    apply (measureReal_biUnion_finset_le U S).trans
    apply (Finset.sum_le_sum hs).trans
    simpa using hU
  have h₀ := (measureReal_mono (μ := p) ht).trans ((measureReal_union_le ..).trans
    (add_le_add hp hh))
  rw [probReal_univ] at h₀
  norm_num at h₀

end Heavy

section Coarse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v u : Fin d → E} {M t ε : ℝ} {x y : E}
    {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {f : W → E} {U : Finset E} {b : ℝ} [FiniteDimensional ℝ E]

def Cloud (p : Measure W) (f : W → E) (t : ℝ) :=
  (∀ w, ‖f w‖ = 1) ∧
    ∀ x : E, ‖x‖ = 1 → p.real {w | |inner ℝ x (f w)| ≤ t} ≤ 1/2

def Centres (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (t M ε b : ℝ) :=
  ∀ (W : Type u) [MeasurableSpace W] (p : Measure W) [IsProbabilityMeasure p]
    (f : W → E), Cloud p f t →
    ∃ v : Fin d → E, Stable v M ∧ ∀ i, thick p f ε b (v i)

theorem centres (ht : 0 < t) (hd : d ≤ Module.finrank ℝ E) :
    ∃ M ε b : ℝ, 0 < M ∧ 0 < ε ∧ 0 < b ∧ M*(2*ε) ≤ 1/2 ∧ Centres.{u,_} E d t M ε b := by
  letI := FiniteDimensional.proper ℝ E
  let M := budget (t/2) d
  have hm : 0 < M := budget_pos (half_pos ht) _
  let ε := min (t/2) (1/(4*M))
  have he : 0 < ε := by unfold ε; positivity
  have hc : M*(2*ε) ≤ 1/2 := by
    have hr : ε ≤ 1/(4*M) := min_le_right ..
    linarith [(le_div_iff₀ (by positivity)).mp hr]
  obtain ⟨s,hs,hf,h⟩ := (isCompact_sphere (0:E) 1).finite_cover_balls he
  let U := hf.toFinset
  let b : ℝ := 1 / (4*((U.card:ℝ)+1))
  have hb : 0 < b := by unfold b; positivity
  have hu : U.card * b ≤ (1:ℝ)/4 := by
    unfold b
    field_simp
    linarith
  refine ⟨M,ε,b,hm,he,hb,hc,?_⟩
  intro W _ p _ f hp
  have hU (w) : ∃ y ∈ U, dist (f w) y ≤ ε := by
    have hw : f w ∈ Metric.sphere (0:E) 1 := by simp [hp.1]
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (h hw)
    exact ⟨y,hf.mem_toFinset.mpr hy,(Metric.mem_ball.mp hm).le⟩
  have hy (y) (hy : y ∈ U) : ‖y‖ = 1 := by
    simpa [Metric.mem_sphere] using hs (hf.mem_toFinset.mp hy)
  apply choose_centres (t := t/2) _ (half_pos ht) hd
  intro x hx
  exact heavy hx (min_le_left ..) hU hy hb hu (by rw [show 2*(t/2) = t by ring];exact hp.2 x hx)

end Coarse

section Tags

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v u : Fin d → E} {M t ε : ℝ} {x y : E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {f : W → E} {U : Finset E} {b : ℝ} {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype J] {g : J → E} {j : W → J} {σ : Measure J} [FiniteDimensional ℝ E]

def Robust (g : J → E) (σ : Measure J) (d : ℕ) (K b : ℝ) : Prop :=
  ∃ A : Fin d → Set J, (∀ i, ENNReal.ofReal b ≤ σ (A i)) ∧
    ∀ e : Fin d → J, (∀ i, e i ∈ A i) → Stable (g ∘ e) K

omit [FiniteDimensional ℝ E] in
lemma Centres.patches (h : Centres.{u,_} E d t M ε b) (hm : 0 < M)
    (he : M*(2*ε) ≤ 1/2) (hp : Cloud p f t)
    (hj : MeasurePreserving j p σ) (hg : ∀ w, dist (f w) (g (j w)) ≤ ε) :
    Robust g σ d (2*M) b := by
  obtain ⟨v,hv,hh⟩ := h W p f hp
  let A (i : Fin d) := {a : J | dist (v i) (g a) ≤ 2*ε}
  refine ⟨A,?_,?_⟩
  · intro i
    have hy : MeasurableSet (A i) := Set.to_countable _ |>.measurableSet
    rw [← hj.measure_preimage hy.nullMeasurableSet]
    have hi : {w | dist (f w) (v i) ≤ ε} ⊆ j ⁻¹' A i := by
      intro w hw
      refine (dist_triangle _ (f w) _).trans ?_
      rw [dist_comm (v i),two_mul]
      exact add_le_add hw (hg w)
    exact (ENNReal.ofReal_le_ofReal (hh i)).trans (by
      rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono hi)
  · intro e he'
    exact hv.perturb hm he (fun i ↦ he' i)

end Tags

end Alignment
end
