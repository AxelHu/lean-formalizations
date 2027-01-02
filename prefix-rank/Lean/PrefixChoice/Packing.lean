module
public import CantorModuli.Restriction

/-!
# Assigning whole rows

The available set contains the live rows and a reserve.  A row may be
left unused.  No row may be split among distinct bins.
-/

@[expose] public section
namespace PrefixChoice

open scoped Classical
open Finset

variable {I J : Type*}

def Packs (s : Finset I) (t : Finset J) (b : I → ℕ) (d : J → ℕ) : Prop :=
  ∃ f : I → Option J, ∀ j ∈ t, d j ≤ ∑ i ∈ s with f i = some j, b i

variable {s : Finset I} {t : Finset J} {b : I → ℕ} {d : J → ℕ}
variable {i : I} {j : J}

theorem packs_empty : Packs s (∅ : Finset J) b d := by
  exact ⟨fun _ => none, by simp⟩

noncomputable def unpaid (d : J → ℕ) (j : J) (c : ℕ) (k : J) : ℕ :=
  if k = j then d k - c else d k

theorem new_balance (hi : i ∈ s) (f : I → Option J) (j k : J) :
    (∑ a ∈ s with Function.update f i (some j) a = some k, b a) =
      (if j = k then b i else 0) + ∑ a ∈ s.erase i with f a = some k, b a := by
  simp only [sum_filter]
  rw [← add_sum_erase _ _ hi, Function.update_self]
  simp only [Option.some.injEq]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [Function.update_of_ne (mem_erase.mp ha).1]

theorem Packs.part (hi : i ∈ s)
    (h : Packs (s.erase i) t b (unpaid d j (b i))) : Packs s t b d := by
  obtain ⟨f,hf⟩ := h
  refine ⟨Function.update f i (some j),?_⟩
  intro k hk
  rw [new_balance hi]
  have e := hf k hk
  by_cases he : k = j
  · subst k
    simp only [unpaid, ↓reduceIte] at e ⊢
    omega
  simpa [unpaid,he,Ne.symm he] using e

theorem Packs.whole (hi : i ∈ s) (hij : d j ≤ b i)
    (h : Packs (s.erase i) (t.erase j) b d) : Packs s t b d := by
  obtain ⟨f,hf⟩ := h
  refine ⟨Function.update f i (some j),?_⟩
  intro k hk
  rw [new_balance hi]
  by_cases he : k = j
  · subst k
    simp only [↓reduceIte]
    exact hij.trans (Nat.le_add_right _ _)
  exact (hf k (mem_erase.mpr ⟨he,hk⟩)).trans (Nat.le_add_left _ _)

end PrefixChoice
