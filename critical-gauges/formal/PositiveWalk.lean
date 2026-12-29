import SignedBoost

/-! Positive normalized words from a marginal matrix law. The ambient
letter space may include marks with no topology. For ordinary matrices,
the scalar removed at each step is log |det| divided by the rank. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp FlagRecovery.Barrier.Address
open Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ} {I G : Type} [Group G] {q : I → G} {r : List I → Torus d}

open Critical.Selected (diagonalMean)
variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
    {X : Type} [MeasurableSpace X] {p : Measure X} [IsProbabilityMeasure p]
    {a : ℕ → (ℕ → X) → Fin d → ℝ}

structure Walk (p : Measure X) (a : ℕ → (ℕ → X) → Fin d → ℝ)
    (g : X → I) (q : I → G) where
  mg : Measurable g
  hq : Continuous q
  scale : X → ℝ
  ms : Measurable scale
  ss : MemLp scale 2 p
  C : List I → SLg (Fin d)
  ct : ∀ n, Continuous fun x => C (readWord x n)
  one : C [] = 1
  app : ∀ u v, state q u = 1 → state q v = 1 → C (u++v) = C u*C v
  dense : DenseIn entries (Set.range (fun w : Loop (p.map g) q => C w.val))
  cost : I → ℝ
  pos : ∀ i, 0 ≤ cost i
  mc : Measurable cost
  sc : MemLp (cost ∘ g) 2 p
  bound : ∀ w, state q w = 1 → ∀ i, |cartan (C w) i| ≤ toll cost w
  read : ∀ n x, state q (readWord (g ∘ x) n) = 1 →
    ∀ i, a n x i = cartan (C (readWord (g ∘ x) n)) i + ∑ j ∈ Finset.range n, scale (x j)

variable {g : X → I} (D : Walk p a g q) (u : Fin d → ℝ) (b : X → ℝ)

def Walk.central (x : X) : ℝ := (∑ i, u i) * D.scale x - b x

def Walk.tag (x : X) : I × ℝ := (g x,D.central u b x)

omit [BorelSpace I] [SecondCountableTopology I] [DiscreteTopology G] [IsTopologicalGroup G]
  [Finite G] [IsProbabilityMeasure p] in
theorem Walk.tag_measurable (mb : Measurable b) : Measurable (D.tag u b) :=
  D.mg.prodMk ((measurable_const.mul D.ms).sub mb)

omit [Finite G] in
theorem Walk.tag_dense (mb : Measurable b) :
    DenseIn entries (Set.range (fun w : Loop (p.map (D.tag u b)) (fun v => q v.1) =>
      (boost D.C w.val).1)) := by
  haveI : IsProbabilityMeasure (p.map (D.tag u b)) :=
    Measure.isProbabilityMeasure_map (D.tag_measurable u b mb).aemeasurable
  apply dense_projection (μ := p.map (D.tag u b)) Prod.fst measurable_fst D.hq D.C
  · intro n i j
    have c : Continuous (fun v : SLg (Fin d) => v.val) := continuous_induced_dom
    have cc := c.comp (D.ct n)
    exact cc.matrix_elem i j
  · rw [Measure.map_map measurable_fst (D.tag_measurable u b mb)]
    exact D.dense

omit [BorelSpace I] [SecondCountableTopology I] [DiscreteTopology G] [IsTopologicalGroup G]
  [Finite G] [IsProbabilityMeasure p] in
theorem Walk.residual (x : ℕ → X) (n : ℕ)
    (ok : state (fun v : I × ℝ => q v.1) (readWord (D.tag u b ∘ x) n) = 1) :
    diagonalMean (cartan (boost D.C (readWord (D.tag u b ∘ x) n)).1) u +
      (boost D.C (readWord (D.tag u b ∘ x) n)).2 =
    diagonalMean (a n x) u - ∑ j ∈ Finset.range n, b (x j) := by
  erw [← state_map (Prod.fst : I × ℝ → I) q] at ok
  have read : (readWord (D.tag u b ∘ x) n).map Prod.fst = readWord (g ∘ x) n :=
    (read_map Prod.fst (D.tag u b ∘ x) n).symm
  rw [read] at ok
  have z : ((readWord (D.tag u b ∘ x) n).map Prod.snd).sum =
      (∑ i, u i) * (∑ j ∈ Finset.range n, D.scale (x j)) -
      ∑ j ∈ Finset.range n, b (x j) := by
    rw [read_map,List.map_map]
    change toll (D.central u b) (readWord x n) = _
    rw [toll_prefix]
    simp only [central,Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [boost,read,z,diagonalMean,LinearMap.coe_mk,AddHom.coe_mk,D.read n x ok,
    mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  ring

end Critical.Returns
