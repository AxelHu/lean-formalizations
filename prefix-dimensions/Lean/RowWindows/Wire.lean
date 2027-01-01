module
public import RowWindows.CutFlow
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Routing with a wire directed from the fine to the coarse end

At each parent the active incoming states, tagged by the child,
are exactly paired with a digit and an active outgoing state.
The same width is maintained everywhere. No division in a field is used.
-/

@[expose] public section
namespace RowWindows.Routing

inductive Wire (b : ℕ → ℕ) (s : ℕ) : {h : ℕ} → Tree h → ℕ → Type
  | tip (a : ℕ) (ha : a ≤ 1) : Wire b s .tip (s * a)
  | step {h k : ℕ} {f : Fin k → Tree h} {r : ℕ} (hr : r ≤ s)
      (a : Fin k → ℕ) (sub : ∀ i, Wire b s (f i) (a i))
      (atParent : (Σ i, Fin (a i)) ≃ Fin (b h) × Fin r) :
      Wire b s (.node k f) r

variable {h s : ℕ} {b : ℕ → ℕ} {t : Tree h} {r : ℕ}

theorem Wire.width (w : Wire b s t r) : r ≤ s := by
  cases w with
  | tip a ha => exact (Nat.mul_le_mul_left s ha).trans (Nat.mul_one s).le
  | step hr => exact hr

theorem wire_exists (b : ℕ → ℕ) (t : Tree h) :
    ∀ (q a : ℕ), a ≤ capacity b t → Nonempty (Wire b (q * slots b h) t (q*a)) := by
  induction t with
  | tip =>
    intro q a ha
    simp only [slots, Nat.mul_one]
    exact ⟨Wire.tip a ha⟩
  | @node h k f ih =>
    intro q a ha
    have hw := Nat.mul_le_mul_left q (ha.trans (capacity_le _ _))
    rw [capacity] at ha
    obtain ⟨c,hc,hs⟩ := split_sum Finset.univ (fun i => capacity b (f i)) a
      (ha.trans (Nat.min_le_right _ _))
    have sub : ∀ i, Nonempty
        (Wire b (q*slots b (h+1)) (f i) (q*b h*c i)) := by
      intro i
      rw [slots, ← Nat.mul_assoc]
      exact ih i (q*b h) (c i) (hc i)
    let counts := fun i => q*b h*c i
    have he : Fintype.card (Σ i, Fin (counts i)) = Fintype.card (Fin (b h) × Fin (q*a)) := by
      simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, counts]
      rw [← Finset.mul_sum, hs, Nat.mul_comm q (b h), Nat.mul_assoc]
    exact ⟨Wire.step hw counts (fun i => Classical.choice (sub i)) (Fintype.equivOfCardEq he)⟩

theorem Wire.bound (w : Wire b s t r) : r * slots b h ≤ s * capacity b t := by
  induction w with
  | tip a ha =>
    simp only [slots,capacity,Nat.mul_one]
    exact (Nat.mul_le_mul_left s ha).trans (Nat.mul_one s).le
  | @step h k f r hr a sub e ih =>
    have he := Fintype.card_congr e
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at he
    have sumle := Finset.sum_le_sum (s := Finset.univ) fun i _ => ih i
    rw [← Finset.sum_mul, ← Finset.mul_sum, he] at sumle
    rw [capacity]
    rcases Nat.le_total (slots b (h+1)) (∑ i, capacity b (f i)) with ht | ht
    · rw [Nat.min_eq_left ht]
      exact Nat.mul_le_mul_right _ hr
    · rw [Nat.min_eq_right ht, slots, ← Nat.mul_assoc, Nat.mul_comm r (b h)]
      exact sumle

/-- One exact common width suffices. As a converse the inequality for
every mixed-depth cut follows from any positive successful width. -/
theorem exact_criterion (hb : 0 < slots b h) (t : Tree h) :
    (∀ n, Cut b t n → slots b h ≤ n) ↔ ∃ s > 0, Nonempty (Wire b s t s) := by
  rw [allCuts]
  constructor
  · intro he
    refine ⟨slots b h,hb,?_⟩
    simpa only [Nat.one_mul] using wire_exists b t 1 (slots b h) he.ge
  · rintro ⟨s,hs,⟨w⟩⟩
    exact le_antisymm (capacity_le _ _) (Nat.le_of_mul_le_mul_left w.bound hs)

end RowWindows.Routing
