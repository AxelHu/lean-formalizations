module
public import PrefixChoice.TradeRoute

/-!
# Word repetition detects equality of endpoints
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable {T D : Board U} {s t z : ℤ} {a b w : RouteWord U}

def laps (a : RouteWord U) : ℕ → RouteWord U
  | 0 => []
  | n+1 => laps a n ++ a

theorem lap_end (T : Board U) (s : ℤ) (w : RouteWord U) (n : ℕ) :
    finish T s (laps w n) = s + (n : ℤ) * finish T 0 w := by
  induction n with
  | zero => simp [laps,finish]
  | succ n ih =>
    rw [laps,finish_append,ih]
    have hu (z : ℤ) : finish T z w = finish T 0 w + z := by
      simpa only [zero_add] using finish_shift T 0 z w
    rw [hu,Nat.cast_succ,add_mul,one_mul]
    omega

theorem short_lap {k n : ℕ} (hk : k ≤ n) (h : can T s (laps w n)) :
    can T s (laps w k) := by
  induction n with
  | zero => rwa [show k = 0 by omega]
  | succ n ih =>
    by_cases he : k = n+1
    · rwa [he]
    exact ih (by omega) (can_append.mp h).1

theorem returns {n : ℕ} (hn : #T.places ≤ n) (h : can T s (laps w n)) :
    finish T s w = s := by
  have hz : finish T 0 w = 0 := by
    by_contra hh
    let f : Fin (n+1) → ↥T.places :=
      fun i => ⟨_,arrive (short_lap (k := i.val) (by omega) h)⟩
    have hi : Function.Injective f := by
      intro i j he
      have h1 : finish T s (laps w i.val) = finish T s (laps w j.val) :=
        congrArg Subtype.val he
      rw [lap_end,lap_end] at h1
      have h2 := mul_right_cancel₀ hh (add_left_cancel h1)
      apply Fin.ext
      omega
    have hb := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin,Fintype.card_coe] at hb
    omega
  simpa only [zero_add,hz] using finish_shift T 0 s w

theorem end_test {n : ℕ} (hn : #T.places ≤ n) (ha : can T s a) (hb : can T s b) :
    finish T s a = finish T s b ↔ can T s (laps (a ++ back b) n) := by
  constructor
  · intro he
    have h1 : can T s (a ++ back b) := can_append.mpr ⟨ha,he.symm ▸ reverse_can hb⟩
    have h2 : finish T s (a ++ back b) = s := by
      rw [finish_append,he,reverse_finish]
    suffices hh : ∀ k, can T s (laps (a ++ back b) k) ∧
        finish T s (laps (a ++ back b) k) = s from (hh n).1
    intro k
    induction k with
    | zero => exact ⟨start ha,rfl⟩
    | succ k ih =>
      rw [laps,can_append,finish_append,ih.2]
      exact ⟨⟨ih.1,h1⟩,h2⟩
  intro h
  have h1 := returns hn h
  rw [finish_append] at h1
  have h2 := reverse_finish T s b
  have hs : Function.Injective (fun z => finish T z (back b)) := by
    intro i j he
    have hi := finish_shift T 0 i (back b)
    have hj := finish_shift T 0 j (back b)
    rw [zero_add] at hi hj
    exact add_left_cancel (hi.symm.trans (he.trans hj))
  exact hs (h1.trans h2.symm)

def same (T D : Board U) (s t : ℤ) := ∀ w, can T s w ↔ can D t w

theorem same.ends (h : same T D s t) (ha : can T s a) (hb : can T s b) :
    finish T s a = finish T s b ↔ finish D t a = finish D t b := by
  let n := max #T.places #D.places
  rw [end_test (n := n) (le_max_left _ _) ha hb,h,
    ← end_test (le_max_right _ _) ((h a).mp ha) ((h b).mp hb)]

end Route

end PrefixChoice.Trade
