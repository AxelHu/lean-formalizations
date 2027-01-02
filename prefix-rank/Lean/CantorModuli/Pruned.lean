module
public import CantorModuli.Bill
public import CantorModuli.Rank

/-!
# Passing to the subtree spanned by a set of leaves

No regularity or order is imposed on the target. The decoder still
sees one independent coordinate per terminal leaf.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset

namespace Forest
variable (T : Forest) {n : ℕ} (s : Finset (T.vertex n))

noncomputable def levels : ℕ → ∀ i, Finset (T.vertex i)
  | 0 => Function.update (fun _ => ∅) n s
  | j+1 => fun i => (levels j (i+1)).image (T.parent i)

noncomputable def above (i : ℕ) := T.levels s (n-i) i

theorem top_level : T.above s n = s := by simp [above,levels]

theorem above_step {i : ℕ} (hi : i < n) :
    T.above s i = (T.above s (i+1)).image (T.parent i) := by
  unfold above
  rw [show n-i = n-(i+1)+1 by omega, levels]

theorem above_empty {i : ℕ} (hi : n < i) :
    T.above s i = ∅ := by simp [above, Nat.sub_eq_zero_of_le hi.le,levels,hi.ne']

theorem has_parent (i : ℕ) (v : T.vertex (i+1)) (hv : v ∈ T.above s (i+1)) :
    T.parent i v ∈ T.above s i := by
  by_cases hi : i < n
  · rw [T.above_step s hi]
    exact mem_image_of_mem _ hv
  simp [T.above_empty s (show n < i+1 by omega)] at hv

noncomputable def pruned : Forest where
  vertex i := ↥(T.above s i)
  finite i := inferInstanceAs (Fintype ↥(T.above s i))
  parent i v := ⟨T.parent i v.val,T.has_parent s i _ v.property⟩

theorem pruned_live : (T.pruned s).Live n := by
  intro i hi u
  change ↥(T.above s i) at u
  obtain ⟨v,hu⟩ := u
  rw [T.above_step s hi] at hu
  obtain ⟨w,hw,hw'⟩ := mem_image.mp hu
  refine ⟨(⟨w,hw⟩ : ↥(T.above s (i+1))),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact Subtype.ext hw'

theorem pruned_leaves : Fintype.card ((T.pruned s).vertex n) = s.card := by
  change Fintype.card ↥(T.above s n) = _
  rw [Fintype.card_coe,T.top_level]

theorem above_inhabited (hs : s.Nonempty) (i : ℕ) (hi : i ≤ n) :
    (T.above s i).Nonempty := by
  induction hi using Nat.decreasingInduction with
  | self => rwa [T.top_level]
  | of_succ _ hi ih =>
    rw [T.above_step s hi]
    exact ih.image _

theorem pruned_one (ht : Fintype.card (T.vertex 0) = 1) (hs : s.Nonempty) :
    Fintype.card ((T.pruned s).vertex 0) = 1 := by
  change Fintype.card ↥(T.above s 0) = _
  rw [Fintype.card_coe]
  have h := card_pos.mpr (T.above_inhabited s hs 0 (Nat.zero_le _))
  have h' := card_le_univ (T.above s 0)
  omega

end Forest
end CantorModuli.Tree
