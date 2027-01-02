module
public import CantorModuli.AllLevels

/-!
# Complete rank test for level-homogeneous trees

The coefficient field appears only on the left of the equivalence.
The very same allocation maximizes the number of retained leaves for
every finite truncation of the two trees.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset
variable {S T : Forest} {p q : ℕ → ℕ} {n : ℕ} {ds : List Rule}

theorem Table.evaluation (r : Regular T q) (ht : Fintype.card (T.vertex 0) = 1)
    (h : Table p q 0 n ds) (hp : ∀ i, 0 < p i) (x : ℕ) :
    ((Forest.served (allocation T p hp r x) n).card:ℚ) =
      (Fintype.card (T.vertex n):ℚ) * best occupied ds x := by
  simpa only [allocation,ht,Nat.cast_one,one_mul,sum_const,card_univ,nsmul_eq_mul]
    using h.attained hp r x

theorem Table.allocation_le (r : Regular T q) (ht : Fintype.card (T.vertex 0) = 1)
    (h : Table p q 0 n ds) {a : T.Charges} (ha : T.Budget p n a)
    {x : ℕ} (hx : ∑ u, a 0 u ≤ x) :
    ((Forest.served a n).card:ℚ) ≤
      (Fintype.card (T.vertex n):ℚ) * best occupied ds x := by
  have hs := h.bound r ha
  rw [ht,Nat.cast_one,one_mul] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh : ∀ u, a 0 u ≤ x :=
    fun u => (single_le_sum (f := a 0) (fun _ _ => Nat.zero_le _) (mem_univ u)).trans hx
  calc
    _ ≤ ∑ _u : T.vertex 0, best occupied ds x :=
      sum_le_sum fun u _ => best_mono _ (hh u)
    _ = _ := by simp [ht]

theorem root_total (r : Regular T q) (ht : Fintype.card (T.vertex 0) = 1)
    (hp : ∀ i, 0 < p i) (x : ℕ) :
    ∑ u, allocation T p hp r x 0 u = x := by
  simp [allocation,ht]

theorem Table.all_depths (r : Regular T q) (ht : Fintype.card (T.vertex 0) = 1)
    (hp : ∀ i, 0 < p i) (x : ℕ) :
    ∃ a : T.Charges, ∀ j (rs : List Rule), Table p q 0 j rs →
      T.Budget p j a ∧ (∑ u, a 0 u) = x ∧
      IsGreatest {k | ∃ b : T.Charges, T.Budget p j b ∧
        (∑ u, b 0 u) ≤ x ∧ (Forest.served b j).card = k} (Forest.served a j).card := by
  let a := allocation T p hp r x
  have hx := root_total r ht hp x
  refine ⟨a,fun j rs h => ⟨allocation_budget hp r x j,hx,
    ⟨a,allocation_budget hp r x j,hx.le,rfl⟩,?_⟩⟩
  rintro k ⟨b,hb,hc,rfl⟩
  have hz := h.allocation_le r ht hb hc
  rw [← h.evaluation r ht hp] at hz
  exact_mod_cast hz

theorem Table.rank_iff_best (K : Type*) [Field K] (g : Regular S p) (r : Regular T q)
    (ht : Fintype.card (T.vertex 0) = 1) (h : Table p q 0 (n+1) ds) (k : ℕ) :
    (∃ (F : Maps S T K) (D : T.vertex (n+1) → S.vertex (n+1) → K), loss F D ≤ k) ↔
    (Fintype.card (T.vertex (n+1)):ℚ) ≤
      (Fintype.card (T.vertex (n+1)):ℚ) * best occupied ds (Fintype.card (S.vertex 0)) + k := by
  rw [feasible K g ht]
  constructor
  · rintro ⟨a,ha,hx,hr⟩
    apply le_trans _ (add_le_add_left (h.allocation_le r ht ha hx) (k:ℚ))
    exact_mod_cast hr
  intro hk
  rw [← h.evaluation r ht g.pos] at hk
  exact ⟨_,allocation_budget g.pos r _ _,(root_total r ht g.pos _).le,by exact_mod_cast hk⟩

end CantorModuli.Tree
