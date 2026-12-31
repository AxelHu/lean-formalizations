module
public import CommutingLifts.LieVerticesColumnSlide

/-!
# Column depths and alternating operators in adjacent generators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Adjacent

/-- Entry i+1 has zero-based row index e i in the columnwise ordering. -/
def Depth (e : ℕ → ℕ) (n : ℕ) :=
  ∀ j, j < n → e j = 0 ∨ (0 < j ∧ e j = e (j-1) + 1)

def start (e : ℕ → ℕ) (j : ℕ) := j - e j

variable {e : ℕ → ℕ} {i j k n : ℕ}

namespace Depth

variable (h : Depth e n)
include h

theorem le (hj : j < n) : e j ≤ j := by
  induction j with
  | zero => simpa using h 0 hj
  | succ j ih =>
    have := ih (by omega)
    rcases h (j+1) hj with he|⟨_,he⟩
    · omega
    · rw [Nat.add_sub_cancel] at he
      omega

theorem between (hj : j < n) (hi : start e j ≤ i) (hij : i ≤ j) :
    start e i = start e j ∧ e i = i - start e j := by
  have := h.le hj
  unfold start at *
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl|hlt
    · omega
    · rcases h (j+1) hj with h0|⟨_,he⟩
      · omega
      · rw [Nat.add_sub_cancel] at he
        have hs : j+1-e (j+1) = j-e j := by omega
        have hle := h.le (show j < n by omega)
        rw [hs] at hi ⊢
        exact ih (by omega) hi (by omega) hle

theorem start_zero (hj : j < n) : e (start e j) = 0 := by
  have he := (h.between hj le_rfl (Nat.sub_le _ _)).2
  simpa using he

theorem active (hj : j < n) (hi : start e j < i) (hij : i ≤ j) : 0 < e i := by
  rw [(h.between hj hi.le hij).2]
  omega

end Depth

variable {A : Type} [Ring A] (s : ℕ → A) (e : ℕ → ℕ)

def sweep : ℕ → A
  | 0 => 1
  | j+1 => sweep j * insert s j (e j)

variable {s e}

theorem alternating (r : Relations s n) (h : Depth e n) (hk : k ≤ n)
    (hi : i < k) (he : 0 < e i) : Anti s (sweep s e k) i := by
  induction k generalizing i with
  | zero => omega
  | succ j ih =>
    have hn : j < n := by omega
    rw [sweep]
    rcases lt_trichotomy (start e j) i with hlt|heq|hgt
    · refine r.extend (h.le hn) hn ?_ hlt (by omega)
      intro t ht htj
      exact ih (by omega) htj (h.active hn ht htj.le)
    · subst i
      exact False.elim (he.ne' (h.start_zero hn))
    · have hij : i < j := hgt.trans_le (Nat.sub_le _ _)
      have := h.le (hi.trans_le hk)
      exact (ih (by omega) hij he).pass (r.early (by omega) hgt hn)

end Adjacent

end LieVertices

end
end CommutingLifts
