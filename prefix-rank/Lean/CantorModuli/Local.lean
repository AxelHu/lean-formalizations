module
public import CantorModuli.Separation
public import CantorModuli.Sparse
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

/-!
# Linear density of rounding in one block

All tests concern integer sizes and clock values. The lower count does
not assume a single nonzero discrepancy. Even the possible record
alphabet is constructed here.
-/

@[expose] public section
namespace CantorModuli.Clock

open Finset

variable (d : Clock)

def alphabet (lo : ℕ → ℕ) (s E t : ℕ) : Finset (ℕ × ℤ) :=
  ((range s) ×ˢ (Icc (-(E:ℤ)) (E:ℤ))).image fun p =>
    (t,(d.b:ℤ)^(lo t + p.1) * p.2)

def labels (lo : ℕ → ℕ) (s E h : ℕ) : Finset (ℕ × ℤ) :=
  (range h).biUnion (d.alphabet lo s E)

theorem labels_small (lo : ℕ → ℕ) (s E h : ℕ) :
    #(d.labels lo s E h) ≤ h * (s * (2*E+1)) := by
  nth_rw 2 [← card_range h]
  apply card_biUnion_le_card_mul
  intro t _
  refine card_image_le.trans ?_
  rw [card_product, card_range, Int.card_Icc]
  apply Nat.mul_le_mul_left
  omega

def Spread (lo : ℕ → ℕ) (s N : ℕ) : Prop :=
  ∀ i t, i+t ≤ N → lo t ≤ d.jump i t ∧ d.jump i t < lo t + s

variable {d} {r : ℕ → ℕ} {n h C E s i K : ℕ} {lo : ℕ → ℕ}

theorem Bounds.contains (g : d.Bounds r (n+h) C E)
    (spread : d.Spread lo s (n+h)) (hi : i < n) :
    record (d.err r) (d.token r) h i ⊆ d.labels lo s E h := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  have ht' : t < h := mem_range.mp (mem_filter.mp ht).1
  obtain ⟨lb,ub⟩ := spread i t (by omega)
  refine mem_biUnion.mpr ⟨t,mem_range.mpr ht',mem_image.mpr
    ⟨(d.jump i t-lo t,d.err r (i+t)),mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact mem_range.mpr (show d.jump i t-lo t < s by omega)
  · have ha := g.plus (i+t) (by omega)
    have hb := g.minus (i+t) (by omega)
    rw [mem_Icc]
    dsimp [err]
    simp only [← Nat.cast_mul]
    omega
  · simp [token,factor, Nat.add_sub_of_le lb]

/-- The lower bound counts paid transitions among the actual n+h steps.
Use h of order log R and k a small fixed fraction of h, where R is
the initial state. The two large-size tests in the statement are
checked for the clocks used in the paper using number theory. -/
theorem Bounds.local_density (g : d.Bounds r (n+h) C E)
    (spread : d.Spread lo s (n+h)) (spacing : d.Gap (n+h) K)
    (large : C * (K*((n+h)*C*E)+(n+h)*C*E) < r 0)
    (small : C*r 0 + (n+h)*C*E < d.modulus (lo h) h) (k : ℕ) :
    (n - volume (h * (s * (2*E+1))) k) * k ≤ h * #(paid (d.err r) (n+h)) := by
  apply many_paid (d.labels_small lo s E h) (fun _ hi => g.contains spread hi)
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have less (a : ℕ) (ha : a < n) : r a < d.modulus (lo h) h :=
    (g.range_in_block a (by omega)).1.trans_lt small
  exact g.distinct spacing large (by omega) (by omega)
    (d.unique_state r (spread i h (by omega)).1 (spread j h (by omega)).1
      (less i hi') (less j hj') (token_match (fun a t => (d.token_zero r a t).mpr) he))

/-- Bounded positive initial states have a direct finite obstruction. -/
theorem short_charge (d : Clock) (r : ℕ → ℕ) (h : ℕ)
    {j : ℕ} (hj : j ≤ d.jump 0 h)
    (positive : 0 < r 0) (small : r 0 < d.modulus j h) :
    0 < #(paid (d.err r) h) := by
  by_contra! hc
  have hz (t : ℕ) (ht : t < h) : d.err r t = 0 := by
    by_contra hf
    have hp : 0 < #(paid (d.err r) h) :=
      card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,hf⟩⟩
    omega
  have ident (t : ℕ) (ht : t ≤ h) : d.factor 0 t * r t = d.q^t * r 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have e := hz t (by omega)
      unfold err at e
      have eq : d.factor t 1 * r (t+1) = d.q * r t := by
        exact_mod_cast sub_eq_zero.mp e
      rw [d.factor_step, zero_add, Nat.mul_assoc, eq, pow_succ', Nat.mul_assoc d.q,
        ← ih (by omega)]
      ring
  have hd := d.unscale (k := j) (h := h) (a := r 0)
    (by rw [← ident h le_rfl]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _)
  exact small.not_ge (Nat.le_of_dvd positive hd)

end CantorModuli.Clock
