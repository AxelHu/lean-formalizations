module
public import PrefixChoice.RepeatedSamples

/-!
# Avoiding simultaneous pattern types in every block
-/

@[expose] public section
noncomputable section
namespace PrefixChoice.Window.Sample
open Finset
open scoped Classical

variable {I V B Ω : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {J X : Type} [DecidableEq J] [Fintype B]

def readable (H : V → X → Prop) (A : Finset I) (x : I → V) :=
  ∃ b, ∀ i ∈ A, H (x i) b

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem reads_label (H : V → X → Prop) (A : Finset I) : reads (readable H A) A := by
  intro x y h
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun i hi => h i hi ▸ hb i hi⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,fun i hi => (h i hi).symm ▸ hb i hi⟩

omit [Fintype I] [Fintype V] [DecidableEq J] in
theorem reads_layers (S : Finset J) (A : J → Finset I) (E : J → (I → V) → Prop)
    (he : ∀ j, reads (E j) (A j)) :
    reads (fun x => ∀ j ∈ S, E j x) (S.biUnion A) := by
  intro x y hxy
  have hk (j) (hj : j ∈ S) := he j x y (fun i hi =>
    hxy i (mem_biUnion.mpr ⟨j,hj,hi⟩))
  exact ⟨fun h j hj => (hk j hj).mp (h j hj),fun h j hj => (hk j hj).mpr (h j hj)⟩

/-- Edges are independent before selection. A single pattern can involve
many layers. Different patterns may overlap arbitrarily. -/
theorem avoid_layers (p : I → V → ℝ) (m : ℕ)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (S : B → Finset J) (A : B → J → Finset I) (E : B → J → (I → V) → Prop)
    (he : ∀ b j, reads (E b j) (A b j))
    (hd : ∀ b, (↑(S b) : Set J).PairwiseDisjoint (A b))
    (hu : ∀ b, ((S b).biUnion (A b)).Nonempty)
    (hk : ∀ i, ∑ b ∈ univ.filter (fun b => i ∈ (S b).biUnion (A b)),
      (∏ j ∈ S b, chance (law p) (E b j)) ^ m *
        (2:ℝ) ^ #((S b).biUnion (A b)) ≤ 1/2) :
    ∃ x : I → Fin m → V, ∀ b, ∃ k, ∃ j ∈ S b, ¬E b j (fun i => x i k) := by
  let F (b) (x : I → V) := ∀ j ∈ S b, E b j x
  have ha : Local (repeated p m) (fun b => (S b).biUnion (A b))
      (fun b => allCols (F b) m) := by
    refine ⟨fun i x => prod_nonneg (fun k _ => hp i (x k)),repeated_total ht m,
      fun b => (reads_layers _ _ _ (he b)).cols m,hu,?_⟩
    intro i
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (hk i)
    rw [chance_cols,show chance (law p) (F b) = _ from
      blocks ht (S b) (A b) (E b) (he b) (hd b)]
  obtain ⟨x,hx⟩ := ha.avoid
  refine ⟨x,fun b => ?_⟩
  have hb := hx b
  unfold allCols F at hb
  push Not at hb
  exact hb

/-- Includes the sibling-distinctness tests by taking the list relation
to be equality on those pairs. -/
theorem avoid_boxes (p : I → V → ℝ) (m : ℕ)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (S : B → Finset J) (A : B → J → Finset I) (H : B → V → X → Prop)
    (hd : ∀ b, (↑(S b) : Set J).PairwiseDisjoint (A b))
    (hu : ∀ b, ((S b).biUnion (A b)).Nonempty)
    (hk : ∀ i, ∑ b ∈ univ.filter (fun b => i ∈ (S b).biUnion (A b)),
      (∏ j ∈ S b, chance (law p) (readable (H b) (A b j))) ^ m *
        (2:ℝ) ^ #((S b).biUnion (A b)) ≤ 1/2) :
    ∃ x : I → Fin m → V, ∀ b, ∃ k, ∃ j ∈ S b,
      ¬∃ c, ∀ i ∈ A b j, H b (x i k) c :=
  avoid_layers p m hp ht S A (fun b j => readable (H b) (A b j))
    (fun _ _ => reads_label _ _) hd hu hk

end PrefixChoice.Window.Sample
