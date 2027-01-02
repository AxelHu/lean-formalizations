module
public import CantorModuli.Record
public import Mathlib.Tactic.Linarith

/-!
# A finite no-return criterion

The interval discrepancy estimate and the separation parameter are
integer inequalities. In the paper the latter comes from the lower
bound for a linear form in two logarithms.
-/

@[expose] public section
namespace CantorModuli.Clock

variable (d : Clock) (r : ℕ → ℕ)

structure Bounds (n C E : ℕ) : Prop where
  upper : ∀ i h, i+h ≤ n → d.q^h ≤ C * d.factor i h
  lower : ∀ i h, i+h ≤ n → d.factor i h ≤ C * d.q^h
  plus : ∀ i < n, d.factor i 1 * r (i+1) ≤ d.q * r i + E
  minus : ∀ i < n, d.q * r i ≤ d.factor i 1 * r (i+1) + E

def Gap (n K : ℕ) : Prop :=
  ∀ i h, 0 < h → i+h ≤ n →
    d.factor i h + K * d.factor i h ≤ K * d.q^h ∨
    d.factor i h + K * d.q^h ≤ K * d.factor i h

variable {d r} {n C E K : ℕ}

theorem Bounds.accumulate (g : d.Bounds r n C E) (i h : ℕ) (endpt : i+h ≤ n) :
    d.factor i h * r (i+h) ≤ d.q^h * r i + (h*C*E) * d.factor i h ∧
    d.q^h * r i ≤ d.factor i h * r (i+h) + (h*C*E) * d.factor i h := by
  induction h generalizing i with
  | zero => simp
  | succ h ih =>
    have hb := g.upper (i+1) h (by omega)
    have hp : 1 ≤ d.factor i 1 := d.factor_pos i 1
    have fac : d.factor i (h+1) = d.factor i 1 * d.factor (i+1) h := by
      rw [Nat.add_comm h 1, d.factor_add]
    have hcost : d.q^h * E ≤ C * d.factor i (h+1) * E := by
      refine Nat.mul_le_mul_right _ (hb.trans ?_)
      apply Nat.mul_le_mul_left
      rw [fac]
      exact Nat.le_mul_of_pos_left _ hp
    have hleft := Nat.mul_le_mul_left (d.q^h) (g.plus i (by omega))
    have hright := Nat.mul_le_mul_left (d.q^h) (g.minus i (by omega))
    obtain ⟨ha,hb⟩ := ih (i+1) (by omega)
    have hm := Nat.mul_le_mul_left (d.factor i 1) ha
    have hn := Nat.mul_le_mul_left (d.factor i 1) hb
    rw [fac] at hcost ⊢
    rw [show i+(h+1)=i+1+h by omega, pow_succ]
    constructor
    · linarith only [hm,hleft,hcost]
    · linarith only [hn,hright,hcost]

theorem Bounds.range_in_block (g : d.Bounds r n C E) (i : ℕ) (hi : i ≤ n) :
    r i ≤ C * r 0 + n*C*E ∧ r 0 ≤ C * (r i + n*C*E) := by
  obtain ⟨ha,hb⟩ := g.accumulate 0 i (by omega)
  rw [zero_add] at ha hb
  have hu := Nat.mul_le_mul_right (r 0) (g.upper 0 i (by omega))
  have hl := Nat.mul_le_mul_right (r i + n*C*E) (g.lower 0 i (by omega))
  have he := Nat.mul_le_mul_right (d.factor 0 i)
    (Nat.mul_le_mul_right E (Nat.mul_le_mul_right C hi))
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (d.factor_pos 0 i)
    linarith only [ha,hu,he]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := i) d.hq)
    linarith only [hb,hl,he]

theorem Bounds.repeat_small (g : d.Bounds r n C E) (spacing : d.Gap n K)
    (i h : ℕ) (hp : 0 < h) (he : i+h ≤ n) (same : r i = r (i+h)) :
    r i ≤ K*(n*C*E) := by
  obtain ⟨ha,hb⟩ := g.accumulate i h he
  rw [← same] at ha hb
  have ht := Nat.mul_le_mul_right (d.factor i h)
    (Nat.mul_le_mul_right E (Nat.mul_le_mul_right C (show h ≤ n by omega)))
  have hz := Nat.mul_le_mul_left K ht
  apply Nat.le_of_mul_le_mul_left _ (d.factor_pos i h)
  rcases spacing i h hp he with pos | neg
  · linarith only [Nat.mul_le_mul_right (r i) pos,Nat.mul_le_mul_left K hb,hz]
  · linarith only [Nat.mul_le_mul_right (r i) neg,Nat.mul_le_mul_left K ha,hz]

theorem Bounds.distinct (g : d.Bounds r n C E) (spacing : d.Gap n K)
    (large : C * (K*(n*C*E)+n*C*E) < r 0)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (same : r i = r j) : i = j := by
  have aux (x y : ℕ) (hlt : x < y) (hy : y ≤ n) (eq : r x = r y) : False := by
    have h : r x ≤ K*(n*C*E) := g.repeat_small spacing x (y-x) (by omega)
      (by omega) (by rwa [Nat.add_sub_of_le hlt.le])
    have hu := (g.range_in_block x (by omega)).2
    exact large.not_ge (hu.trans (Nat.mul_le_mul_left C (Nat.add_le_add_right h _)))
  rcases lt_trichotomy i j with lt | e | gt
  · exact (aux i j lt hj same).elim
  · exact e
  · exact (aux j i gt hi same.symm).elim

end CantorModuli.Clock
