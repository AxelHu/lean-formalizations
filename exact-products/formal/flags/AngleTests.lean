import TwoCutoffs

/-!
Conclude the full single-coordinate payment from two transfer tests.
The rival law may be different at every scale, and deletions are not
included in the bound on its rare event.
-/

noncomputable section
namespace FlagRecovery.Gain
open Real MeasureTheory Set InformationTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {η g ε q : ℝ}

def Comparison (Ω : Type*) [MeasurableSpace Ω] (η g ε q : ℝ) : Prop :=
  ∃ (P Q : ℕ → Measure Ω)
    (_ : ∀ n, IsProbabilityMeasure (P n)) (_ : ∀ n, IsProbabilityMeasure (Q n))
    (E : ℕ → Set Ω) (a : ℝ), 0 < a ∧
    (∀ᶠ n in atTop, klDiv (P n) (Q n) ≠ ∞) ∧
    Tendsto (fun n : ℕ => (klDiv (P n) (Q n)).toReal / (n:ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (Q n).real (E n) ≤ exp (-(a * n))) ∧
    ∀ᶠ n in atTop, ∃ (x y : Ω → ℝ) (D : Set Ω),
      Integrable x (P n) ∧ Integrable y (P n) ∧
      (∀ u, 0 ≤ x u) ∧ (∀ u, 0 ≤ y u) ∧
      (∫ u, y u ∂P n) = (∫ u, x u ∂P n) ∧
      (∫ u, x u ∂P n) ≤ q+ε ∧ (∫ u, tail x u ∂P n) ≤ ε ∧
      MeasurableSet (D ∪ E n) ∧ (P n).real D ≤ ε ∧
      (∀ u ∉ D ∪ E n, min (x u+g) (1-η) ≤ y u+ε) ∧
      (∀ u ∉ D ∪ E n, min (x u) (1-ε) ≤ y u+ε)

def Tests (Ω : Type*) [MeasurableSpace Ω] (q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 →
    ∃ g : ℝ, 0 < g ∧ g ≤ η ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → Comparison Ω η g ε q

theorem Comparison.bound (h : Comparison Ω η g ε q) (gp : 0 < g)
    (up : g ≤ η) (ep : 0 < ε) : g * (1-2*η-(q+ε)) ≤ 5*ε := by
  obtain ⟨P,Q,hp,hq,E,a,ap,fin,sub,rare,evt⟩ := h
  have lim := Posterior.rare_event E ap fin sub rare
  obtain ⟨n,⟨x,y,D,hx,hy,xp,yp,eq,cap,tiny,me,del,first,second⟩,small⟩ :=
    (evt.and (lim.eventually (gt_mem_nhds ep))).exists
  have b := mean hx hy xp yp gp up ep.le ep.le me first second
  have few : (P n).real (D ∪ E n) ≤ 2*ε := by
    have s := measureReal_union_le (μ := P n) D (E n)
    linarith only [s,del,small]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left cap _) gp.le).trans (b.trans ?_)
  linarith only [few,tiny,eq]

theorem Tests.full (h : Tests Ω q) (nn : 0 ≤ q) : 1 ≤ q := by
  by_contra! deficit
  let η := (1-q)/4
  have ep : 0 < η := by unfold η; linarith
  have el : η < 1 := by unfold η; linarith
  obtain ⟨g,gp,up,test⟩ := h η ep el
  let ε := g*η/10
  have pos : 0 < ε := by unfold ε; positivity
  have small : ε < 1 := by
    have b := mul_le_of_le_one_left ep.le (up.trans el.le)
    unfold ε
    linarith
  have bound := (test ε pos small).bound gp up pos
  have gl := mul_le_of_le_one_left pos.le (up.trans el.le)
  have fact : g * (1 - q) = 40*ε := by unfold ε η; ring
  have fact' : g * η = 10*ε := by unfold ε; ring
  nlinarith only [fact,fact',bound,gl,pos]

end FlagRecovery.Gain
