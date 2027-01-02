module
public import PrefixChoice.LocalPrices

/-!
# Independent list tests on disjoint levels and repeated columns
-/

@[expose] public section
noncomputable section
namespace PrefixChoice.Window.Sample
open Finset
open scoped Classical

variable {I V B Ω : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {J : Type} {p : I → V → ℝ}

theorem blocks [DecidableEq J] (hp : ∀ i, ∑ x, p i x = 1)
    (S : Finset J) (A : J → Finset I) (E : J → (I → V) → Prop)
    (he : ∀ j, reads (E j) (A j)) (hd : (↑S : Set J).PairwiseDisjoint A) :
    chance (law p) (fun x => ∀ j ∈ S, E j x) =
      ∏ j ∈ S, chance (law p) (E j) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold chance
    simp only [notMem_empty,false_implies,implies_true,ite_true,prod_empty]
    exact law_total hp
  | @insert j s hj ih =>
    rw [coe_insert,Set.pairwiseDisjoint_insert] at hd
    have hs : reads (fun x => ∀ k ∈ s, E k x) (s.biUnion A) := by
      intro x y h
      have hk (k) (hks : k ∈ s) := he k x y (fun i hi => h i (mem_biUnion.mpr ⟨k,hks,hi⟩))
      exact ⟨fun h k hks => (hk k hks).mp (h k hks),fun h k hks => (hk k hks).mpr (h k hks)⟩
    have hf : Disjoint (A j) (s.biUnion A) := by
      refine disjoint_left.mpr fun i hi h => ?_
      obtain ⟨k,hk,hik⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hd.2 k hk (fun he => hj (he ▸ hk))) hi hik
    have hm : (fun x => ∀ k ∈ insert j s, E k x) =
        (fun x => E j x ∧ ∀ k ∈ s, E k x) := by
      funext x
      exact propext (forall_mem_insert j s (fun k => E k x))
    rw [hm,prod_insert hj,← ih hd.1,independent hp (he j) hs hf]

def repeated (p : I → V → ℝ) (m : ℕ) (i : I) (x : Fin m → V) :=
  ∏ k, p i (x k)

omit [Fintype I] [DecidableEq I] in
theorem repeated_total (hp : ∀ i, ∑ x, p i x = 1) (m : ℕ) (i : I) :
    ∑ x, repeated p m i x = 1 := by
  unfold repeated
  rw [← Fintype.prod_sum (fun (_ : Fin m) => p i)]
  simp [hp]

def transpose (I V : Type) (m : ℕ) : (I → Fin m → V) ≃ (Fin m → I → V) :=
  ⟨fun x k i => x i k,fun x i k => x k i,fun _ => rfl,fun _ => rfl⟩

def allCols (E : (I → V) → Prop) (m : ℕ) (x : I → Fin m → V) :=
  ∀ k, E (fun i => x i k)

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem reads.cols {E : (I → V) → Prop} {A : Finset I} (h : reads E A) (m : ℕ) :
    reads (allCols E m) A := by
  intro x y hxy
  apply forall_congr'
  intro k
  exact h _ _ fun i hi => congrFun (hxy i hi) k

theorem chance_cols (p : I → V → ℝ) (E : (I → V) → Prop) (m : ℕ) :
    chance (law (repeated p m)) (allCols E m) = chance (law p) E ^ m := by
  let Q (x : I → V) := if E x then law p x else 0
  calc
    _ = ∑ y : Fin m → I → V, ∏ k, Q (y k) := by
      apply Fintype.sum_equiv (transpose I V m)
      intro x
      by_cases he : allCols E m x
      · rw [ite_eq_left he]
        unfold law repeated
        rw [prod_comm]
        refine prod_congr rfl fun k _ => ?_
        exact (ite_eq_left (show E (transpose I V m x k) from he k)).symm
      · rw [ite_eq_right he]
        unfold allCols at he
        push Not at he
        obtain ⟨k,hk⟩ := he
        exact (prod_eq_zero (mem_univ k) (show Q (transpose I V m x k) = 0 from
          ite_eq_right hk)).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) => Q),prod_const,card_univ,Fintype.card_fin]
      rfl

end PrefixChoice.Window.Sample
