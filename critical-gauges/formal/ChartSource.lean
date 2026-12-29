import FreshLetters
import TiedSingularity
import BinaryGauge
import Coordinates
import TracePrice
import ShuffleTest

/-! Build the stochastic data for the selected-prefix theorem directly
from a law of independent marked pairs. This step also isolates the
geometric inputs from estimates on stopping times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Measure Filter Topology Set Function
open FlagRecovery.Barrier.Passage
namespace Critical.Selected

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [Countable A] [StandardBorelSpace A]
    {E R T : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace R] [TopologicalSpace R] [MeasurableSpace T]
    {I : Type} [Fintype I]

abbrev Paths (M A : Type) := (ℕ → M) × (ℕ → A)

def pad {B : Type} (b : B) (n : ℕ) (w : Fin n → B) (i : ℕ) :=
  if h : i < n then w ⟨i,h⟩ else b

theorem pad_measurable {B : Type} [MeasurableSpace B] (b : B) (n : ℕ) :
    Measurable (pad b n) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i < n
  · simpa only [pad,dif_pos h] using (measurable_pi_apply (⟨i,h⟩ : Fin n) :
      Measurable (fun w : Fin n → B => w ⟨i,h⟩))
  · simp only [pad,dif_neg h,measurable_const]

def observed (p : Measure (M × A)) [IsProbabilityMeasure p] (n : ℕ) (z : Paths M A) :=
  information (fun i => p.condKernel (z.1 i)) n z.2

def known (n : ℕ) (g : Paths M A → ℝ) :=
  ∃ a : (Fin n → M × A) → ℝ, Measurable a ∧ g = a ∘ pastOf n pack

omit [Nonempty A] [Countable A] [StandardBorelSpace A] in
theorem known_longer {n m : ℕ} (b : M × A) (h : m ≤ n)
    {g : Paths M A → ℝ} (hg : known m g) :
    ∃ a : (ℕ → M × A) → ℝ, Measurable a ∧ g = a ∘ (pad b n ∘ pastOf n pack) := by
  obtain ⟨a,ma,rfl⟩ := hg
  refine ⟨a ∘ letters m,ma.comp (letters_meas m),?_⟩
  funext y
  apply congrArg a
  funext i
  simp only [comp_apply,letters,pad,dif_pos (i.isLt.trans_le h)]
  rfl

variable (p : Measure (M × A)) [IsProbabilityMeasure p]
    {s : ℝ} {x : ℕ → Paths M A → ℝ} {v : ℕ → Paths M A → I → ℝ}
    {f : (ℕ → M) → (ℕ → A) → E}

/-- Deterministic regularity and chart hypotheses. The future condition
is tested on the original stream of pairs in a fixed frame. -/
structure Geometry (p : Measure (M × A)) [IsProbabilityMeasure p]
    (R : Type*) [MeasurableSpace R] [TopologicalSpace R]
    (v : ℕ → Paths M A → I → ℝ) (f : (ℕ → M) → (ℕ → A) → E) where
  output : ∀ m, Measurable (f m)
  frame : ℕ → (ℕ → M × A) → R
  adapted : ∀ n, Measurable (frame n)
  stable : ∀ n z y, (∀ i < n, z i = y i) → frame n z = frame n y
  G : ℕ → Set (R × (ℕ → M × A))
  measurable : ∀ k, MeasurableSet (G k)
  nested : Monotone G
  opened : ∀ k t, IsOpen {r | (r,t) ∈ G k}
  cell : ∀ r, ∀ᵐ t ∂stream p, ∃ k, (r,t) ∈ G k
  valid : Set (Paths M A)
  full : ∀ᵐ y ∂marked p, y ∈ valid
  K : ℕ → ℝ
  L : ℕ → ℝ
  hK : ∀ k, 0 < K k
  hL : ∀ k, 0 < L k
  image : ∀ m k n y, scaledChart
    (f m '' {a | letters n a = letters n y ∧ (m,a) ∈ valid ∧
      (frame n (pack (m,a)),restOf n pack (m,a)) ∈ G k}) (K k) (L k) (v n (m,y))

def build_walk (b : M × A)
    (hx : ∀ n, known n (x n)) (hi : ∀ n, known n (gain s x (observed p) v n))
    (g : Geometry p R v f) :
    ChartWalk (marked p) (stream p) (ℕ → M × A) R s x (observed p) v f where
  output := g.output
  past n := pad b n ∘ pastOf n pack
  tail n := restOf n pack
  frame := g.frame
  mp n := (pad_measurable b n).comp ((letters_meas n).comp (packed p).measurable)
  mt n := (fresh_law (packed p) n).measurable
  mf := g.adapted
  ind n := (fresh_indep (packed p) n).comp (pad_measurable b n) measurable_id
  law n := (fresh_law (packed p) n).map_eq
  adapted := by
    intro n j h
    obtain ⟨a,ma,ea⟩ := known_longer b h (hx j)
    obtain ⟨c,mc,ec⟩ := known_longer b h (hi j)
    exact ⟨a,c,ma,mc,ea,ec⟩
  G := g.G
  measurable := g.measurable
  nested := g.nested
  opened := g.opened
  cell := g.cell
  valid := {z | z ∈ g.valid ∧ z.2 ∈ feasible (fun i => p.condKernel (z.1 i))}
  full := g.full.and (marked_feasible p)
  K := g.K
  L := g.L
  hK := g.hK
  hL := g.hL
  boxes := by
    filter_upwards [(conditional_stream p).2] with m hm k n
    rw [hm]
    refine cylinder_windows _ (n := n) ?_ (fun _ ha => ha.1.2) ?_
    · intro a a' he
      exact congrArg (pad b n) (funext fun i => Prod.ext rfl (congrFun he i))
    · intro y _
      obtain ⟨u,hu,lip⟩ := g.image m k n y
      have stable (a : ℕ → A) :
          g.frame n (pad b n (pastOf n pack (m,a))) = g.frame n (pack (m,a)) := by
        apply g.stable
        intro i hi
        simp only [pad,dif_pos hi,pastOf]
      let D := {a | letters n a = letters n y ∧ (m,a) ∈ g.valid ∧
        (g.frame n (pack (m,a)),restOf n pack (m,a)) ∈ g.G k}
      suffices h : ∀ X : Set E, X ⊆ f m '' D → scaledChart X (g.K k) (g.L k) (v n (m,y)) by
        apply h
        apply image_mono
        intro a ha
        exact ⟨ha.1,ha.2.1.1,by rw [← stable a]; exact ha.2.2⟩
      intro X sub
      let r : X → ↥(f m '' D) := fun z => ⟨z.val,sub z.property⟩
      exact ⟨u ∘ r,fun z => hu (r z),fun z w => lip (r z) (r w)⟩

end Critical.Selected
