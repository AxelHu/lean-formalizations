module
public import CantorModuli.ExactRank

/-!
# Vanishing error, worst branch and prepaid copies
-/

@[expose] public section
namespace CantorModuli
open scoped Classical
open Finset

theorem best_full (p : List Rule) (x : ℕ) :
    best occupied p x = 1 ↔ 0 < minimumCount p x := by
  induction p generalizing x with
  | nil => simp [best,occupied,minimumCount,Nat.pos_iff_ne_zero]
  | cons d ds ih =>
    rw [minimumCount,← ih]
    constructor
    · intro he
      apply (best_le_one _ _).antisymm
      by_contra! hh
      have hlt : ∑ i ∈ range d.dst, best occupied ds (d.split x i) <
          ∑ _i ∈ range d.dst, (1:ℚ) :=
        sum_lt_sum (fun _ _ => best_le_one _ _)
          ⟨d.extra x,mem_range.mpr (d.rem_lt _),by rw [d.least]; exact hh⟩
      rw [d.full,he,sum_const,card_range,nsmul_eq_mul] at hlt
      exact (lt_irrefl _ hlt)
    intro hh
    apply (best_le_one _ _).antisymm
    rw [← d.mean_const 1]
    apply d.mean_mono
    intro i _
    rw [← hh]
    exact best_mono _ (Nat.le_add_right _ _)

namespace Tree

variable {S T : Forest} {p q : ℕ → ℕ} {n : ℕ} {ds : List Rule}

theorem exact_zero (K : Type*) [Field K] :
    (∃ (F : Maps S T K) (D : T.vertex (n+1) → S.vertex (n+1) → K), Converts (n+1) F D)
      ↔ ∃ (F : Maps S T K) (D : T.vertex (n+1) → S.vertex (n+1) → K), loss F D ≤ 0 := by
  constructor
  · rintro ⟨F,D,h⟩
    have hh : Hits univ F D := fun v _ x => h x v
    have he := hh.card_le
    rw [card_univ] at he
    exact ⟨F,D,by omega⟩
  rintro ⟨F,D,h⟩
  obtain ⟨s,G,E,hs,he⟩ := extract F D
  have hu : s = univ := eq_univ_of_card _ (by omega)
  subst s
  exact ⟨G,E,fun x v => hs v (mem_univ _) x⟩

theorem Regular.nonzero (r : Regular T q) (ht : Fintype.card (T.vertex 0) = 1) (j : ℕ) :
    0 < Fintype.card (T.vertex j) := by
  induction j with
  | zero => rw [ht]; decide
  | succ i ih => rw [r.count]; exact Nat.mul_pos ih (r.pos _)

/-- The ceiling obstruction and the least-populated path give exactly
the same zero-error threshold. -/
theorem Table.exact_iff (K : Type*) [Field K] (g : Regular S p) (r : Regular T q)
    (ht : Fintype.card (T.vertex 0) = 1) (h : Table p q 0 (n+1) ds) :
    (∃ (F : Maps S T K) (D : T.vertex (n+1) → S.vertex (n+1) → K), Converts (n+1) F D)
      ↔ 0 < minimumCount ds (Fintype.card (S.vertex 0)) := by
  rw [exact_zero,h.rank_iff_best K g r ht,Nat.cast_zero,add_zero,← best_full]
  have hN : 0 < (Fintype.card (T.vertex (n+1)):ℚ) := by exact_mod_cast r.nonzero ht _
  constructor
  · intro hh
    exact (best_le_one _ _).antisymm ((le_of_mul_le_mul_left (by rwa [mul_one]) hN))
  intro hx
  rw [hx,mul_one]

end Tree
end CantorModuli
