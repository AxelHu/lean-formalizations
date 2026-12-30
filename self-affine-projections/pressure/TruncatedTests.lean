import RenewalBounds
import MarkedStrings

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {Ω C R : Type*} [Fintype Ω] [NormedField R]
  {P : Law Ω} {letter : Ω → ℕ → C} {L : Rates} {N n l : ℕ}
  {w : Ω → ℕ → ℕ → R}

variable {Y : Type*} [SeminormedAddCommGroup Y] {D : ℝ} {b : Ω → R}

theorem multiplied_tail (hw : Rule L P letter w l n) (hp : Independent P letter)
    (hn : n ≤ N) (k : ℕ) (hD : 0 ≤ D) (hb : ∀ x, ‖b x‖ ≤ D) :
    l1 P (fun x => b x * product (w x) l n - b x * approx N n k (w x) l) ≤
      D * (L.ratio ^ (k+1) * L.total ^ n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_mean hw hp hn k) hD)
  unfold l1
  rw [← avg_mul]
  apply avg_le
  intro x
  dsimp only
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

variable [Fintype C] [Nonempty C] {T : (Ω → R) →+ Y} {e : ℝ}
  {k m : ℕ} {s : Finset ℕ}

theorem retained_test (hw : Rule L P letter w l n) (N : ℕ)
    (hD : 0 ≤ D) (hb : ∀ x, ‖b x‖ ≤ D) (hs : s.card ≤ m) (hread : Reads letter s b)
    (he : 0 ≤ e) (test : Tests T letter (m+k) e) :
    ‖T (fun x => b x * approx N n k (w x) l)‖ ≤
      e * ((Fintype.card C : ℝ) ^ (m+k) * D) * ((1 / L.a) ^ k * L.total ^ n) := by
  let f := fun q : Paths N n => fun x => b x * leaf (w x) l 0 q
  have eq : (fun x => b x * approx N n k (w x) l) = ∑ q ∈ keep N n k, f q := by
    funext x
    rw [sum_apply, approx, mul_sum]
  have each (q : Paths N n) (hq : q ∈ keep N n k) :
      ‖T (f q)‖ ≤ e * ((Fintype.card C : ℝ) ^ (m+k) * D) * L.cost q := by
    have card := (card_union_le s (marks q n)).trans (Nat.add_le_add hs (keep_marks hq))
    have read : Reads letter (s ∪ marks q n) (f q) := by
      intro x y eqs
      exact congrArg₂ (· * ·) (hread x y (fun i hi => eqs i (mem_union_left _ hi)))
        (leaf_reads hw q x y (fun i hi => eqs i (mem_union_right _ hi)))
    have sup (x : Ω) : ‖f q x‖ ≤ D * L.cost q := by
      dsimp only [f]
      rw [norm_mul]
      exact mul_le_mul (hb x) (leaf_sup hw q x) (norm_nonneg _) hD
    refine (string_test he test card read (mul_nonneg hD (L.cost_nn _)) sup).trans_eq ?_
    ring
  rw [eq, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum each).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (retained_cost L N n k)
    (mul_nonneg he (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hD))

def projectionError (L : Rates) (n m k c : ℕ) (D e : ℝ) :=
  e * ((c : ℝ) ^ (m+k) * D) * ((1 / L.a) ^ k * L.total ^ n) +
    2 * (D * (L.ratio ^ (k+1) * L.total ^ n))

/-- Projecting against a difference of two contractions, with end factors
    already included in b. -/
theorem product_test (hw : Rule L P letter w l n) (hp : Independent P letter)
    (hn : n ≤ N) (hD : 0 ≤ D) (hb : ∀ x, ‖b x‖ ≤ D) (hs : s.card ≤ m)
    (hread : Reads letter s b) (he : 0 ≤ e) (test : Tests T letter (m+k) e)
    (bound : ∀ g, ‖T g‖ ≤ 2 * l1 P g) :
    ‖T (fun x => b x * product (w x) l n)‖ ≤
      projectionError L n m k (Fintype.card C) D e := by
  let f := fun x => b x * product (w x) l n
  let g := fun x => b x * approx N n k (w x) l
  have h1 : ‖T g‖ ≤ _ := retained_test hw N hD hb hs hread he test
  have h2 := (bound (f-g)).trans (mul_le_mul_of_nonneg_left
    (multiplied_tail hw hp hn k hD hb) (by norm_num))
  have h3 := norm_add_le (T g) (T (f-g))
  rw [← map_add, add_sub_cancel] at h3
  exact h3.trans (add_le_add h1 h2)

end Scan

end FlagRecovery.Pressure
