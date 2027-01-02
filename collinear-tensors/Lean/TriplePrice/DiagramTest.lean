module
public import TriplePrice.BondRecord

@[expose] public section
noncomputable section
namespace TriplePrice.Flags
open Module Submodule Finset

variable {K X Y I : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]


/-- The input and output arrows are the physical boundary maps. Taking
sets accommodates several letters and more than one allowed map. -/
structure Diagram (K X Y : Type*) {I : Type*} (W : I → Type*) [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] where
  input : ∀ i, Set (X →ₗ[K] W i)
  edge : ∀ i j, Set (W i →ₗ[K] W j)
  output : ∀ i, Set (W i →ₗ[K] Y)

namespace Diagram

variable (G : Diagram K X Y W)

def Trial (D E : ∀ i, Steps K (W i)) :=
  (∀ i, ∀ A ∈ G.input i, ∀ x, A x ∈ (D i).atLevel 0) ∧
  (∀ i j, ∀ A ∈ G.edge i j, ∀ u, ((E i).atLevel u).map A ≤ (D j).atLevel u) ∧
  (∀ i, ∀ A ∈ G.output i, ∀ u > (0 : ℝ), ∀ x ∈ (E i).atLevel u, A x = 0)

def Metric (U : Degree K X) (V : Degree K Y) (D E : ∀ i, Degree K (W i)) :=
  Standard U ∧ Standard V ∧
  (∀ i, ∀ A ∈ G.input i, Contractive U (D i) A) ∧
  (∀ i j, ∀ A ∈ G.edge i j, Contractive (E i) (D j) A) ∧
  (∀ i, ∀ A ∈ G.output i, Contractive (E i) V A)

variable [FiniteDimensional K X] [FiniteDimensional K Y] [∀ i, FiniteDimensional K (W i)]

theorem trial {U : Degree K X} {V : Degree K Y} {D E : ∀ i, Degree K (W i)}
    (h : G.Metric U V D E) : G.Trial (fun i => (D i).steps) (fun i => (E i).steps) := by
  obtain ⟨hu,hv,h₁,h₂,h₃⟩ := h
  refine ⟨?_, fun i j A hA u => carries_arrow (h₂ i j A hA) u, ?_⟩
  · intro i A hA x
    have hm : x ∈ U.step 0 := by rw [standard_low hu le_rfl]; exact mem_top
    exact carries_arrow (h₁ i A hA) 0 ⟨x,hm,rfl⟩
  intro i A hA u hp x hx
  have hm : A x ∈ V.step u := carries_arrow (h₃ i A hA) _ ⟨x,hx,rfl⟩
  rwa [standard_high hv hp, mem_bot] at hm

variable [Fintype I]

def Admits (q : ∀ i, Fin (finrank K (W i)) → ℝ) :=
  ∀ D E, G.Trial D E →
    ∀ (B : ∀ i, Basis (Fin (finrank K (W i))) K (W i))
      (a b : ∀ i, Fin (finrank K (W i)) → ℝ),
    (∀ i, (D i).Splits (B i) (a i)) →
    (∀ i, (E i).Splits (B i) (b i)) →
    (∀ i, Monotone (fun j => b i j - a i j)) →
    ∑ i, ∑ j, q i j * (b i j - a i j) ≤ 0

variable {P : Type*} [Fintype P]

/-- Comparison for every tuple in the trivial polar cone. In particular
the same two endpoint flags at a bond work for every incident letter. -/
theorem test {U : Degree K X} {V : Degree K Y} {D E : ∀ i, Degree K (W i)}
    (h : G.Metric U V D E)
    (w : P → ℝ) (hw : ∀ v, 0 ≤ w v) (s : ∀ i, P → Fin (finrank K (W i)) → ℝ)
    (hs : ∀ i, Recorded (D i) (E i) w (s i))
    (q : ∀ i, Fin (finrank K (W i)) → ℝ)
    (hm : ∀ i, Antitone (q i)) (hn : ∀ i j, 0 ≤ q i j) (ha : G.Admits q) :
    ∑ v, w v * (∑ i, ∑ j, q i j * s i v j) ≤ 0 := by
  choose B a b hB hC hd ht using fun i =>
    bond (D i) (E i) w hw (s i) (hs i) (q i) (hm i) (hn i)
  have hu := ha _ _ (G.trial h) B a b hB hC hd
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => ?_) hu
  simpa only [mul_sum] using ht i

end Diagram
end TriplePrice.Flags
