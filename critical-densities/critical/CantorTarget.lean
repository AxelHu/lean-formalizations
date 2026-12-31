import CantorPins
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The explicit invariant compactum, constructed by the contraction theorem. -/
noncomputable section
namespace Critical.Cantor
open TopologicalSpace Metric

abbrev Space := NonemptyCompacts Point

def transform (K : Space) : Space :=
  ⟨⟨left '' (K : Set Point) ∪ right '' (K : Set Point),
    (K.isCompact.image (LipschitzWith.of_dist_le' left_dist).continuous).union
      (K.isCompact.image (LipschitzWith.of_dist_le' right_dist).continuous)⟩,
    (K.nonempty.image left).inl⟩

theorem near (X Y : Space) (x : Point) (hx : x ∈ X) :
    ∃ y ∈ (Y : Set Point), dist x y ≤ dist X Y := by
  obtain ⟨y,hy,h⟩ := Y.isCompact.exists_infDist_eq_dist Y.nonempty x
  refine ⟨y,hy,?_⟩
  rw [← h]
  exact infDist_le_hausdorffDist_of_mem (s := (X : Set Point)) hx (edist_ne_top X Y)

theorem follow (X Y : Space) (p : Point) (hp : p ∈ (transform X : Set Point)) :
    ∃ q ∈ (transform Y : Set Point), dist p q ≤ 61/100 * dist X Y := by
  change p ∈ left '' (X : Set Point) ∪ right '' (X : Set Point) at hp
  rcases hp with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · obtain ⟨y,hy,h⟩ := near X Y x hx
    exact ⟨left y,Or.inl ⟨y,hy,rfl⟩,(left_dist x y).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))⟩
  · obtain ⟨y,hy,h⟩ := near X Y x hx
    exact ⟨right y,Or.inr ⟨y,hy,rfl⟩,(right_dist x y).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))⟩

def ratio : NNReal := ⟨61/100,by norm_num⟩

theorem contract : ContractingWith ratio transform := by
  refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
  · change (61:ℝ)/100 < 1
    norm_num
  intro X Y
  change hausdorffDist (transform X : Set Point) (transform Y : Set Point) ≤
    61/100 * dist X Y
  apply hausdorffDist_le_of_mem_dist (by positivity) (follow X Y)
  rw [dist_comm X Y]
  exact follow Y X

def dust : Space := ContractingWith.fixedPoint transform contract

theorem attractor : Attractor (dust : Set Point) := by
  refine ⟨dust.isCompact,dust.nonempty,?_⟩
  have eq : transform dust = dust := contract.fixedPoint_isFixedPt
  exact congrArg (fun X : Space => (X : Set Point)) eq.symm

theorem unique (K : Set Point) (h : Attractor K) : K = (dust : Set Point) := by
  let X : Space := ⟨⟨K,h.compact⟩,h.ne⟩
  have eq : transform X = X := by
    apply SetLike.coe_injective
    exact h.split.symm
  exact congrArg (fun s : Space => (s : Set Point)) (contract.fixedPoint_unique eq)

/-- No geometric or analytic hypothesis is left to supply for this conclusion. -/
theorem example_exists :
    ∃ K : Set Point, Attractor K ∧ (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      ∀ z : Point, ∃ u v, 0 ≤ u ∧ u < v ∧ Set.Icc u v ⊆ distance z '' K :=
  ⟨dust,attractor,unique,attractor.separation,every_centre attractor⟩

end Critical.Cantor
