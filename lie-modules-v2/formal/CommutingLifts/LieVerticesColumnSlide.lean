module
public import CommutingLifts.LieVerticesAdjacentLift

/-!
# Alternating the next letter using a short insertion sum
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Adjacent

variable {A : Type} [Ring A] (s : ℕ → A)

/-- Insert the letter j+1 on the right in any of k+1 positions, with signs. -/
def insert (j : ℕ) : ℕ → A
  | 0 => 1
  | k+1 => 1 - s j * insert (j-1) k

def Anti (x : A) (i : ℕ) := x * s i = -x

variable {s} {i j k n : ℕ} {x : A}

theorem Anti.pass (h : Anti s x i) {a : A} (ha : a * s i = s i * a) :
    Anti s (x*a) i := by
  unfold Anti at *
  rw [mul_assoc,ha,← mul_assoc,h,neg_mul]

theorem Anti.sub (h : Anti s x i) {y : A} (hy : Anti s y i) : Anti s (x-y) i := by
  unfold Anti at *
  rw [sub_mul,h,hy,neg_sub_neg,neg_sub]

theorem Anti.add (h : Anti s x i) {y : A} (hy : Anti s y i) : Anti s (x+y) i := by
  unfold Anti at *
  rw [add_mul,h,hy,neg_add]

namespace Relations

variable (r : Relations s n)
include r

theorem early (hi : 1 ≤ i) (hgap : i < j-k) (hj : j < n) :
    insert s j k * s i = s i * insert s j k := by
  induction k generalizing j with
  | zero => simp [insert]
  | succ k ih =>
    rw [insert,sub_mul,mul_sub,one_mul,mul_one,mul_assoc,
      ih (show i < j-1-k by omega) (by omega),← mul_assoc,
      ← r.apart _ _ hi (show i+1 < j by omega) hj,mul_assoc]

theorem late (hk : k ≤ j) (hi : j+1 < i) (hn : i < n) :
    insert s j k * s i = s i * insert s j k := by
  induction k generalizing j with
  | zero => simp [insert]
  | succ k ih =>
    rw [insert,sub_mul,mul_sub,one_mul,mul_one,mul_assoc,
      ih (show k ≤ j-1 by omega) (by omega),← mul_assoc,
      r.apart _ _ (by omega) hi hn,mul_assoc]

theorem tip (hk : k+1 ≤ j) (hn : j < n) (hx : 0 < k → Anti s x (j-1)) :
    Anti s (x * insert s j (k+1)) j := by
  have h₀ : Anti s (x - x * s j) j := by
    unfold Anti
    rw [sub_mul,mul_assoc,r.invol _ (by omega) hn,mul_one,neg_sub]
  cases k with
  | zero => simpa [insert,mul_sub] using h₀
  | succ k =>
    have h₁ : Anti s (x * (s j * s (j-1))) j := by
      have hb := r.braid (j-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hb
      have e := hx (by omega)
      unfold Anti at e ⊢
      rw [mul_assoc,hb,mul_assoc,← mul_assoc x,e,neg_mul]
    rw [insert,insert,mul_sub,mul_one,mul_sub,mul_one,mul_sub,sub_sub_eq_add_sub]
    rw [add_sub_right_comm, ← mul_assoc (s j), ← mul_assoc x]
    exact h₀.add (h₁.pass (r.late (by omega) (by omega) hn))

theorem extend (hk : k ≤ j) (hn : j < n)
    (hx : ∀ i, j-k < i → i < j → Anti s x i) (hi : j-k < i) (hij : i ≤ j) :
    Anti s (x * insert s j k) i := by
  induction k generalizing i j x with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl|hlt
    · exact r.tip hk hn (fun _ => hx _ (by omega) (by omega))
    · rw [insert,mul_sub,mul_one,← mul_assoc]
      apply (hx i hi hlt).sub
      refine ih (j := j-1) (by omega) (by omega) ?_ (by omega) (by omega)
      intro t ht ht'
      exact (hx t (by omega) (by omega)).pass
        (r.apart _ _ (by omega) (by omega) hn).symm

end Relations
end Adjacent

end LieVertices

end
end CommutingLifts
