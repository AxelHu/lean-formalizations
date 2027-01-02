module
public import PrefixChoice.ProductCaps

/-!
# Recursive lower bounds from many prefixes at each retained cut
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

/-- A sequence of cuts. The parameter a is the number of single-site
tests. Each true branching test ends at the original terminal depth. -/
inductive Cuts (a r : ℕ) : Finset (ℕ → α) → ℕ → ℕ → Prop
  | stop {T : Finset (ℕ → α)} (hn : T.Nonempty) (n : ℕ) : Cuts a r T n 0
  | step {T : Finset (ℕ → α)} {n l k : ℕ}
      (hs : (r-1)*a^l < #(nodes T n))
      (ht : ∀ x ∈ nodes T n, Cuts a r (tails T x) l k) :
      Cuts a r T (n+l) (k+1)

theorem Mesh.witness [Fintype X] (hm : Mesh H r) (hr : 0 < r)
    (h : Cuts (Fintype.card X) r T n j) :
    ∃ b : Fin n → X, r^j ≤ #(read H T b) := by
  induction h with
  | @stop S hn n =>
    obtain ⟨x,hx⟩ := hn
    obtain ⟨b,hb⟩ := hm.words ({seg n x} : Finset (Fin n → α)) (by simp only [card_singleton]; omega)
    rw [pow_zero]
    exact ⟨b,card_pos.mpr ⟨seg n x,mem_filter.mpr
      ⟨mem_image_of_mem _ hx,hb _ (mem_singleton_self _)⟩⟩⟩
  | @step S n l k hs _ ih =>
    rw [pow_succ']
    exact hm.choose_common hr hs _ ih

theorem Mesh.cut_cap [Fintype X] (hm : Mesh H r) (hr : 0 < r)
    (h : Cuts (Fintype.card X) r T n j) (hc : Capped H T K n) : r^j ≤ K := by
  obtain ⟨b,hb⟩ := hm.witness hr h
  exact hb.trans (hc n le_rfl b)

/-- Eliminate the intermediate entropies from the stopping recurrence.
A shifted geometric bound works even if the last level falls between cuts. -/
theorem stop_bound {A D : ℝ} (hA : 1 ≤ A)
    (f : ℕ → ℝ) (h0 : f 0 = 0)
    (h : ∀ i < n, f (i+1) ≤ A*f i + (A-1)*D) :
    f n + D ≤ A^n * D := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hp := ih fun i hi => h i (by omega)
    have hu := mul_le_mul_of_nonneg_left hp (show 0 ≤ A by linarith)
    rw [pow_succ']
    linarith only [hu,h n (by omega)]

end PrefixChoice.Window
