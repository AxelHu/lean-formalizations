module
public import CommutingLifts.LieVerticesClasses

/-!
# When a single pair first becomes equivalent
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

namespace Path

variable (s : Setoid X) (a b : X)

abbrev bind := Setoid.ker fun i => if s i a then Quotient.mk s b else Quotient.mk s i

theorem bind_iff (i j : X) : bind s a b i j ↔
    s i j ∨ (s i a ∧ s j b) ∨ (s i b ∧ s j a) := by
  rw [Setoid.ker_def]
  by_cases hi : s i a
  · by_cases hj : s j a
    · simp [hi,hj,s.trans hi (s.symm hj)]
    · rw [ite_eq_left hi,ite_eq_right hj,Quotient.eq]
      have ne : ¬ s i j := fun he => hj (s.trans (s.symm he) hi)
      simp only [hi,hj,ne,true_and,and_false,or_false,false_or]
      exact ⟨s.symm,s.symm⟩
  · by_cases hj : s j a
    · rw [ite_eq_right hi,ite_eq_left hj,Quotient.eq]
      have ne : ¬ s i j := fun he => hi (s.trans he hj)
      simp [hi,hj,ne]
    · simp [hi,hj,Quotient.eq]

theorem le_bind : s ≤ bind s a b :=
  fun i j h => (bind_iff s a b i j).mpr (Or.inl h)

theorem bound_pair : bind s a b a b :=
  (bind_iff s a b a b).mpr (Or.inr (Or.inl ⟨s.refl a,s.refl b⟩))

theorem contains_pair {t : Setoid X} (h : s ≤ t) (k : t a b) : bind s a b ≤ t := by
  intro i j he
  rcases (bind_iff s a b i j).mp he with hh|⟨hi,hj⟩|⟨hi,hj⟩
  · exact h hh
  · exact t.trans (h hi) (t.trans k (t.symm (h hj)))
  · exact t.trans (h hi) (t.trans (t.symm k) (t.symm (h hj)))

theorem atom_pair {t : Setoid X} (h : s < t) (k : t ≤ bind s a b) : t = bind s a b := by
  apply le_antisymm k
  apply contains_pair _ _ _ h.le
  by_contra he
  apply h.not_ge
  intro i j hij
  rcases (bind_iff s a b i j).mp (k hij) with hh|⟨hi,hj⟩|⟨hi,hj⟩
  · exact hh
  · exact False.elim (he (t.trans (t.symm (h.le hi)) (t.trans hij (h.le hj))))
  · exact False.elim (he (t.trans (t.symm (h.le hj)) (t.trans (t.symm hij) (h.le hi))))

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
