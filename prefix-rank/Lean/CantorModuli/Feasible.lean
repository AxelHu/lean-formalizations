module
public import CantorModuli.Tokens

/-!
# The least demand, level by level
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset
namespace Forest

variable {n : ℕ} {T : Forest} {s : Finset (T.vertex n)}
variable {p : ℕ → ℕ} {a : T.Charges}

theorem Budget.dominates (h : T.Budget p n a)
    (hp : ∀ i, 0 < p i) (hs : ∀ v ∈ s, 0 < a n v) (i : ℕ) (hi : i ≤ n)
    (v : (T.pruned s).vertex i) :
    (T.pruned s).bill p (fun _ => 1) n i v ≤ a i (T.embed s i v) := by
  let b := (T.pruned s).bill p (fun _ => 1) n
  have hb := (T.pruned s).bill_prices p _ hp (fun _ => Nat.one_pos) (T.pruned_live s)
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [hb.leaf v]
    exact hs _ (T.embed_mem s v)
  | of_succ j hj ih =>
    have z := hb.lower j hj v
    rw [one_mul] at z
    have hz : p j * (b j v-1) < p j * a j (T.embed s j v) := by
      refine z.trans_le (le_trans (sum_le_sum fun w _ => ih w) ?_)
      rw [T.down_pruned s v (a (j+1))]
      refine le_trans ?_ (h _ hj (T.embed s j v))
      rw [below,sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    have hs' := Nat.lt_of_mul_lt_mul_left hz
    exact Nat.le_of_pred_lt hs'

theorem Budget.pays (h : T.Budget p n a) (hp : ∀ i, 0 < p i)
    (hs : ∀ v ∈ s, 0 < a n v) :
    (T.pruned s).quote p (fun _ => 1) n ≤ ∑ u, a 0 u := by
  apply le_trans (sum_le_sum fun v _ => h.dominates hp hs 0 (Nat.zero_le _) v)
  rw [T.sum_pruned s 0 (a 0)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem demand_iff (hp : ∀ i, 0 < p i) (m : ℕ) :
    (T.pruned s).quote p (fun _ => 1) n ≤ m ↔
      ∃ a : T.Charges, T.Budget p n a ∧ (∑ u, a 0 u) ≤ m ∧
        ∀ v ∈ s, 0 < a n v := by
  constructor
  · intro hm
    refine ⟨_,T.extend_budget s hp,?_,T.leaf_demand s p⟩
    rw [T.sum_all]
    exact hm
  rintro ⟨a,ha,hm,hs⟩
  exact (ha.pays hp hs).trans hm

noncomputable def served (a : T.Charges) (n : ℕ) := univ.filter fun v => 0 < a n v

end Forest

/-- Rank feasibility expressed entirely in elementary token counts. -/
theorem feasible (K : Type*) [Field K] {S T : Forest} {p : ℕ → ℕ} (g : Regular S p)
    (ht : Fintype.card (T.vertex 0) = 1) (i r : ℕ) :
    (∃ (F : Maps S T K) (D : T.vertex (i+1) → S.vertex (i+1) → K),
      loss F D ≤ r) ↔
    ∃ a : T.Charges, T.Budget p (i+1) a ∧ (∑ u, a 0 u) ≤ Fintype.card (S.vertex 0) ∧
      Fintype.card (T.vertex (i+1)) ≤ (Forest.served a (i+1)).card + r := by
  rw [rank_budget K g ht]
  constructor
  · rintro ⟨s,hs,hm⟩
    obtain ⟨a,b,ha,hh⟩ := (Forest.demand_iff g.pos _).mp hm
    refine ⟨a,b,ha,le_trans hs (Nat.add_le_add_right (card_le_card ?_) _)⟩
    exact fun v hv => mem_filter.mpr ⟨mem_univ _,hh _ hv⟩
  rintro ⟨a,b,ha,hs⟩
  exact ⟨_,hs,(Forest.demand_iff g.pos _).mpr ⟨a,b,ha,fun _ hv => (mem_filter.mp hv).2⟩⟩

end CantorModuli.Tree
