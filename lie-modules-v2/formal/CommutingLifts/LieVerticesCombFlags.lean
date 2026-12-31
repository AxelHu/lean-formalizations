module
public import CommutingLifts.LieVerticesCellCount

/-!
# A triangular flag basis on the partition lattice with factorially many combs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {X Y : Type}

namespace Partition

open scoped Flags.Complement

variable [Fintype X]

theorem over_pair [Nontrivial X] (a : X)
    (small : ∀ (b : X) (h : b ≠ a), ∃ r, Target (contract h a) r)
    (y : Partners a) :
    ∃ v : Rule y.val ⊤,
      v.Single ((Fintype.card X : ℤ) - 1 - 1) ∧
      Fintype.card v.cells = (Fintype.card X - 2).factorial ∧
      ∀ x, v.point x = none → ∀ i ∈ x.val, Spine a i := by
  obtain ⟨b,rfl⟩ := (partners a).surjective y
  obtain ⟨r,hr⟩ := small b.val b.property
  exact above b.property hr

omit [Fintype X] in
theorem before [Nontrivial X] (a : X) (y : Partners a) :
    Short ⊥ y.val ∧ (⊥ : Setoid X) ≠ y.val := by
  obtain ⟨b,rfl⟩ := (partners a).surjective y
  exact ⟨pair_short b.property,strict b.property⟩

theorem step [Nontrivial X] (a : X)
    (small : ∀ (b : X) (h : b ≠ a), ∃ r, Target (contract h a) r) :
    ∃ r, Target a r := by
  choose B ha hb hc using over_pair a small
  let A := fun y => (before a y).1.rule
  have hl : ⊥ ≤ cut a := bot_le
  have hr : cut a ≤ ⊤ := le_top
  refine ⟨Complement.glue hl hr antichain A B,?_,?_,?_⟩
  · exact Complement.concentration hl hr antichain A B (fun _ => 1)
      (fun y => (before a y).1.one (before a y).2) ha
  · rw [Complement.count hl hr antichain A B
      (fun y => (before a y).1.count bot_le) hb,mate_size,one_mul]
    have h : Fintype.card X - 2 + 1 = Fintype.card X - 1 := by
      have := Fintype.one_lt_card (α := X)
      omega
    exact (congrArg (· * (Fintype.card X - 2).factorial) h.symm).trans
      ((Nat.factorial_succ _).symm.trans (congrArg Nat.factorial h))
  · intro x hx i hi
    obtain ⟨y,hy⟩ := Complement.contains hl hr antichain A B x hx
    have h := (Complement.critical hl hr antichain A B x hy).mp hx
    have hu := hc y _ h.2
    rcases x.property.total i hi y.val hy with he|he
    · rcases (before a y).1 i bot_le he with eq|eq
      · rw [eq]
        exact fun _ _ h => Or.inr h
      · rw [eq]
        exact hu _ (Cut.upper x hy).property.first
    · exact hu i (mem_filter.mpr ⟨hi,he⟩)

theorem rooted_basis (a : X) : ∃ r, Target a r := by
  suffices ∀ n : ℕ, ∀ {Y : Type} [Fintype Y] (y : Y),
      Fintype.card Y ≤ n → ∃ r, Target y r from this _ a le_rfl
  intro n
  induction n with
  | zero =>
    intro Y _ y h
    have := Fintype.card_pos_iff.mpr (show Nonempty Y from ⟨y⟩)
    omega
  | succ n ih =>
    intro Y _ y h
    cases subsingleton_or_nontrivial Y
    · exact trivial y
    apply step y
    intro b hb
    apply ih
    rw [tail_size]
    omega

end Partition
end Flags

end LieVertices

end
end CommutingLifts
