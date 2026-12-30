module
public import CommutingLifts.LieProportionsPeriod
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Lex

/-!
# The least positive return of a degree word and proper powers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces

open Series

variable {α : Type} {n : ℕ}

theorem as_word (x : List (Fin n)) (hp : 0 < x.length) (hl : x.length ≤ n) :
    ∃ w : Word n, string w = x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨v,hv⟩ : ∃ v : Fin (k+1) → Fin n, List.ofFn v = x := by
    rw [← (show x.length = k+1 from hk)]
    exact ⟨x.get,List.ofFn_get _⟩
  exact ⟨⟨⟨k,by omega⟩,v⟩,hv⟩

theorem string_length (w : Word n) : (string w).length = w.1.val+1 := List.length_ofFn

theorem repeats {x w : List α} {m : ℕ} (h : w ++ x = x ++ w)
    (hl : w.length = x.length * m) : w = (List.replicate m x).flatten := by
  induction m generalizing w with
  | zero => simpa using hl
  | succ m ih =>
    rw [Nat.mul_succ] at hl
    have hle : x.length ≤ w.length := by omega
    have ht := congrArg (List.take x.length) h
    rw [List.take_append_of_le_length hle, List.take_append_of_le_length le_rfl,
      List.take_length] at ht
    have hw : w = x ++ w.drop x.length := by
      conv => lhs; rw [← List.take_append_drop x.length w, ht]
    set y := w.drop x.length
    have hy : y ++ x = x ++ y := by
      have hh : (x ++ y) ++ x = x ++ (x ++ y) := by rw [← hw, h]
      rw [List.append_assoc] at hh
      exact List.append_cancel_left hh
    have len : y.length = x.length*m := by simp only [y, List.length_drop]; omega
    rw [List.replicate_succ, List.flatten_cons, ← ih hy len, hw]

def FreeRotation (w : List α) : Prop := ∀ i : ℕ, 0 < i → i < w.length → w.rotate i ≠ w

theorem least_shift {w : List α} {j : ℕ} (hj : 0 < j) (hr : w.rotate j = w) :
    ∃ k, 0 < k ∧ k ≤ j ∧ w.rotate k = w ∧ k ∣ w.length := by
  have h : ∃ k, 0 < k ∧ w.rotate k = w := ⟨j,hj,hr⟩
  let k := Nat.find h
  have hp : 0 < k ∧ w.rotate k = w := Nat.find_spec h
  refine ⟨k,hp.1,Nat.find_min' h ⟨hj,hr⟩,hp.2,Nat.dvd_of_mod_eq_zero ?_⟩
  have hm (t : ℕ) : w.rotate (k*t) = w := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hp.2]
  have hs : w.rotate (w.length % k) = w := by
    calc
      _ = (w.rotate (k * (w.length / k))).rotate (w.length % k) := by rw [hm]
      _ = w := by rw [List.rotate_rotate, Nat.add_comm, Nat.mod_add_div, List.rotate_length]
  by_contra he
  exact Nat.find_min h (Nat.mod_lt _ hp.1) ⟨Nat.pos_of_ne_zero he,hs⟩

theorem primitive_free {w : Word n} (h : ¬periodic w) : FreeRotation (string w) := by
  intro j hj hlt hr
  obtain ⟨k,hp,hk,he,m,hm⟩ := least_shift hj hr
  have hk' : k < (string w).length := hk.trans_lt hlt
  let x := (string w).take k
  have hx : x.length = k := by unfold x; rw [List.length_take, min_eq_left hk'.le]
  have hen := string_length w
  have hm' : m ≤ n := (Nat.le_mul_of_pos_left m hp).trans (hm ▸ (by omega : (string w).length ≤ n))
  have hm2 : 2 ≤ m := by
    by_contra! hm0
    have : k*m ≤ k := (Nat.mul_le_mul_left k (show m ≤ 1 by omega)).trans (Nat.mul_one k).le
    omega
  obtain ⟨r,hr'⟩ := as_word x (by omega) (by omega)
  apply h
  refine ⟨(⟨m-2,by omega⟩,r), ?_⟩
  change string w = (List.replicate (m-2+2) (string r)).flatten
  rw [Nat.sub_add_cancel hm2, hr']
  apply repeats (hl := by rw [hx, hm])
  rw [List.rotate_eq_drop_append_take hk'.le] at he
  calc
    _ = (x ++ (string w).drop k) ++ x := by rw [List.take_append_drop]
    _ = x ++ string w := by rw [List.append_assoc, he]

theorem free_primitive {w : Word n} (h : FreeRotation (string w)) : ¬periodic w := by
  rintro ⟨⟨m,r⟩, he⟩
  let x := string r
  let y := (List.replicate (m.val+1) x).flatten
  have hL : string w = x ++ y := he.trans (by rw [expand, List.replicate_succ, List.flatten_cons])
  have hR : string w = y ++ x := he.trans (by
    simp only [expand]
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton])
  have hp : 0 < x.length := by unfold x; rw [string_length]; omega
  have hy : 0 < y.length := by
    unfold y
    rw [List.replicate_succ, List.flatten_cons, List.length_append]
    omega
  apply h x.length hp (by rw [hL,List.length_append]; omega)
  rw [hL,List.rotate_append_length_eq,← hR,← hL]

end Necklaces

end LieProportions

end
end CommutingLifts
