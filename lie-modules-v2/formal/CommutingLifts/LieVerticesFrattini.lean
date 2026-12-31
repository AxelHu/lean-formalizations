module
public import CommutingLifts.LieVerticesSubgroupCut

/-!
# One-degree cohomology with a vanishing test from the same matching
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D P : Type} [Lattice D] [OrderTop D] [Group P]
namespace Chart

open Subgroup

variable {l z : D} (c : Chart P l) {p : ℕ} [hp : Fact p.Prime]

def rank (p : ℕ) (U : Subgroup P) : ℤ := Nat.log p U.index

def Good (p : ℕ) (r : Rule l ⊤) :=
  r.Single (rank p (c.sub l)) ∧
  ∀ x, r.point x = none → ∀ g, Radical g → g ∈ c.sub l

variable [Finite P] (grp : IsPGroup p P)

include grp in
theorem lower_rank (hl : l ≤ z) (hz : IsCoatom (c.sub z))
    (y : Complement l z ⊤) : rank p (c.sub y.val) = rank p (c.sub l) - 1 := by
  have he := relIndex_mul_index (c.mono (base y))
  rw [c.prime hl hz grp y,mul_comm] at he
  unfold rank
  rw [← he,Nat.log_mul_base hp.out.one_lt index_ne_zero]
  omega

variable [Fintype D]

include grp in
theorem join (hl : l ≤ z) (hz : IsCoatom (c.sub z))
    (ih : ∀ y : Complement l z ⊤, ∃ r, (c.above (base y)).Good p r) :
    ∃ r, c.Good p r := by
  choose B hB using ih
  let A := fun y => (c.atom hl hz grp y).rule
  let anti := c.anti hl hz grp
  refine ⟨Complement.glue hl le_top anti A B,?_,?_⟩
  · apply Complement.concentration hl le_top anti A B (fun _ => 1)
    · exact fun y => (c.atom hl hz grp y).one (c.different hl hz y)
    · intro y
      rw [← c.lower_rank grp hl hz y]
      exact (hB y).1
  · intro x hx g hg
    obtain ⟨y,hy⟩ := Complement.contains hl le_top anti A B _ hx
    have he := (Complement.critical hl le_top anti A B _ hy).mp hx
    have hgy : g ∈ c.sub y.val := (hB y).2 _ he.2 g hg
    have hm := (c.meet y.val z).symm.trans (congrArg c.sub y.property.2)
    rw [← hm]
    exact ⟨hgy,hg _ hz⟩

include grp in
theorem exists_rule : ∃ r, c.Good p r := by
  suffices ∀ n : ℕ, ∀ {x : D} (d : Chart P x),
      (d.sub x).index ≤ n → ∃ r, d.Good p r from this _ c le_rfl
  intro n
  induction n with
  | zero =>
    intro x d h
    exact absurd h (not_le.mpr index_pos)
  | succ n ih =>
    intro x d h
    by_cases he : x = ⊤
    · subst x
      refine ⟨(Short.singleton ⊤).rule,?_,?_⟩
      · rw [rank,d.top,index_top,Nat.log_of_lt hp.out.one_lt,Nat.cast_zero]
        exact Short.zero _
      · intro t ht g hg
        rw [d.top]
        exact mem_top g
    obtain ⟨w,hw,hz⟩ := d.maximal he
    apply d.join grp hw hz
    intro y
    apply ih
    change (d.sub y.val).index ≤ n
    have lt : d.sub x < d.sub y.val := lt_of_le_not_ge (d.mono (base y))
      (fun e => d.different hw hz y (le_antisymm (base y) (d.reflect (base y) le_rfl e)))
    exact Nat.le_of_lt_succ (lt_of_lt_of_le (index_strictAnti lt) h)

end Chart
end Flags

end LieVertices

end
end CommutingLifts
