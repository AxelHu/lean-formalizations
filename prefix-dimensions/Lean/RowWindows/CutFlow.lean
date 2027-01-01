module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Mixed-depth cuts in a finite rooted tree

A vertex with h levels still to go has capacity equal to the product
of the last h demands. Taking the root alone is allowed as a cut.
-/

@[expose] public section
namespace RowWindows.Routing

inductive Tree : ℕ → Type
  | tip : Tree 0
  | node {h : ℕ} (k : ℕ) (child : Fin k → Tree h) : Tree (h+1)

variable {h k : ℕ} {b : ℕ → ℕ}

def slots (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => b h * slots b h

def capacity (b : ℕ → ℕ) : {h : ℕ} → Tree h → ℕ
  | 0, .tip => 1
  | h+1, .node _ f => min (slots b (h+1)) (∑ i, capacity b (f i))

inductive Cut (b : ℕ → ℕ) : {h : ℕ} → Tree h → ℕ → Prop
  | top {h : ℕ} (t : Tree h) : Cut b t (slots b h)
  | split {h k : ℕ} {f : Fin k → Tree h} {n : Fin k → ℕ}
      (hn : ∀ i, Cut b (f i) (n i)) : Cut b (.node k f) (∑ i, n i)

theorem capacity_cut (b : ℕ → ℕ) (t : Tree h) : Cut b t (capacity b t) := by
  induction t with
  | tip => exact Cut.top .tip
  | @node h k f ih =>
    rw [capacity]
    rcases Nat.le_total (slots b (h+1)) (∑ i, capacity b (f i)) with ht | ht
    · rw [Nat.min_eq_left ht]
      exact .top _
    · rw [Nat.min_eq_right ht]
      exact .split ih

theorem capacity_le (b : ℕ → ℕ) (t : Tree h) : capacity b t ≤ slots b h := by
  cases t with
  | tip => exact le_rfl
  | node => rw [capacity]; exact Nat.min_le_left _ _

theorem Cut.lower {t : Tree h} {n : ℕ} (hc : Cut b t n) : capacity b t ≤ n := by
  induction hc with
  | top t => exact capacity_le _ _
  | split _ ih =>
    rw [capacity]
    exact (Nat.min_le_right _ _).trans (Finset.sum_le_sum fun i _ => ih i)

theorem allCuts {t : Tree h} :
    (∀ n, Cut b t n → slots b h ≤ n) ↔ capacity b t = slots b h := by
  constructor
  · intro h
    exact le_antisymm (capacity_le _ _) (h _ (capacity_cut b t))
  · intro he n hn
    rw [← he]
    exact hn.lower

theorem split_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ) :
    ∀ r ≤ ∑ i ∈ s, c i, ∃ a : ι → ℕ, (∀ i, a i ≤ c i) ∧ ∑ i ∈ s, a i = r := by
  induction s using Finset.induction_on with
  | empty =>
    intro r hr
    simp at hr
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [hr]⟩
  | @insert i s hi ih =>
    intro r hr
    rw [Finset.sum_insert hi] at hr
    obtain ⟨a,hc,he⟩ := ih (r-c i) (by omega)
    refine ⟨fun j => if j = i then min r (c i) else a j,?_,?_⟩
    · intro j
      dsimp only
      split
      · subst j; exact Nat.min_le_right _ _
      · exact hc j
    · have hx : ∑ j ∈ s, (if j = i then min r (c i) else a j) = ∑ j ∈ s, a j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [hji]
      rw [Finset.sum_insert hi, hx, he, ite_eq_left rfl]
      omega

end RowWindows.Routing
