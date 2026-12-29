import FreshFrames

/-! A selected-prefix singularity theorem, valid also for continuously
distributed marks. Both the frame and the test can vary with the past. -/
noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure ProbabilityTheory Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

variable {X P R T : Type*} [MeasurableSpace P]

def From (p : X → P) (U : Set X) := ∃ A, MeasurableSet A ∧ U = p ⁻¹' A

theorem first_from {p : X → P} {U : ℕ → Set X} {n : ℕ}
    (adapt : ∀ m ≤ n, From p (U m)) : From p (first U n) := by
  classical
  let A (m : ℕ) := if h : m ≤ n then (adapt m h).choose else ∅
  have facts (m : ℕ) (h : m ≤ n) : MeasurableSet (A m) ∧ U m = p ⁻¹' A m := by
    rw [show A m = _ from dif_pos h]
    exact (adapt m h).choose_spec
  have mae (m : ℕ) : MeasurableSet (A m) := by
    by_cases h : m ≤ n
    · exact (facts m h).1
    · simp only [A,dif_neg h,MeasurableSet.empty]
  refine ⟨first A n,first_measurable mae n,?_⟩
  rw [at_first]
  ext y
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by simpa only [(facts n le_rfl).2] using a,fun m h => by simpa only [(facts m h.le).2] using b m h⟩
  · rintro ⟨a,b⟩
    exact ⟨by rw [(facts n le_rfl).2]; exact a,fun m h => by rw [(facts m h.le).2]; exact b m h⟩

def test (x gap : X → ℝ) (b c : ℝ) := {y | 0 ≤ x y ∧ b + c * wave (x y) < gap y}

theorem test_from {x g : X → ℝ} {p : X → P} {b c : ℝ}
    (fac : ∃ u v : P → ℝ, Measurable u ∧ Measurable v ∧ x = u ∘ p ∧ g = v ∘ p) :
    From p (test x g b c) := by
  obtain ⟨u,v,mu,mv,rfl,rfl⟩ := fac
  have mw : Measurable (fun y => wave (u y)) := by
    have h := (measurable_const (a := (1:ℝ))).max mu
    exact (Real.continuous_sqrt.measurable.comp mu).mul
      (Real.continuous_sqrt.measurable.comp ((measurable_const.max h.log).log))
  exact ⟨test u v b c,(measurableSet_le measurable_const mu).inter
    (measurableSet_lt (measurable_const.add (measurable_const.mul mw)) mv),rfl⟩

variable {E Ω J : Type*} [MetricSpace E] [MeasurableSpace Ω]
    {I : Type} [Fintype I]

def Windows (ν : Measure Ω) (p : Ω → P) (B : Set Ω) (f : Ω → E)
    (K L : ℝ) (v : Ω → I → ℝ) (info : Ω → ℝ) : Prop :=
  ∃ (A : Type) (_ : Countable A) (w : Ω → A),
    (∀ a, MeasurableSet (w ⁻¹' {a})) ∧
    (∀ y y', w y = w y' → p y = p y') ∧
    ∀ a, ∀ y ∈ w ⁻¹' {a} ∩ B,
      ENNReal.ofReal (Real.exp (-info y)) ≤ ν (w ⁻¹' {a}) ∧
      scaledChart (f '' ((w ⁻¹' {a}) ∩ B)) K L (v y)

omit [MeasurableSpace P] [Fintype I] in
theorem Windows.bill {ν : Measure Ω} {p : Ω → P} {B : Set Ω} {f : Ω → E}
    {K L : ℝ} {v : Ω → I → ℝ} {info : Ω → ℝ}
    (h : Windows ν p B f K L v info) (U : Set P) :
    WordCharts ν B f K L v info (p ⁻¹' U) := by
  obtain ⟨A,ac,w,mw,adapt,h⟩ := h
  refine ⟨A,ac,w,mw,fun a y hy => ⟨?_,h a y ⟨hy.1.2,hy.2⟩⟩⟩
  intro y' hy'
  have eq := adapt y' y ((show w y' = a from hy').trans (show w y = a from hy.1.2).symm)
  exact (show p y' ∈ U by rw [eq]; exact hy.1.1)

end Critical.Selected
