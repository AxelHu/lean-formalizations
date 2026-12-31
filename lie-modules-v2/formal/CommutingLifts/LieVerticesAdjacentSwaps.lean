module
public import CommutingLifts.LieVerticesAdjacentWords

/-!
# The first coordinate of a normal word
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Adjacent

open Dynkin Equiv

def simple (n i : ℕ) : Sn n := letterSwap n i (i+1)

variable {i j k m n : ℕ}

theorem simple_val (hi : 1 ≤ i) (hn : i < n) :
    Perm.ofSubtype (simple n i) = swap i (i+1) :=
  Dynkin.swap_apply _ _ (mem_Icc.mpr ⟨hi, by omega⟩) (mem_Icc.mpr ⟨by omega, hn⟩)

theorem relations (n : ℕ) : Relations (simple n) n where
  invol i hi hin := by
    apply Perm.ofSubtype_injective
    rw [map_mul, simple_val hi hin, map_one, swap_mul_self]
  apart i j hi hij hj := by
    apply Perm.ofSubtype_injective
    rw [map_mul, map_mul, simple_val hi (show i < n by omega), simple_val (by omega) hj]
    ext x
    simp only [Perm.mul_apply, swap_apply_def]
    split_ifs <;> omega
  braid i hi hin := by
    apply Perm.ofSubtype_injective
    simp only [map_mul, simple_val hi (show i < n by omega), simple_val (by omega) hin]
    rw [swap_mul_swap_mul_swap (by omega) (by omega),
      swap_comm i (i+1), swap_comm (i+1) (i+1+1),
      swap_mul_swap_mul_swap (by omega) (by omega), swap_comm i (i+1+1)]

variable {M : Type} [Monoid M] (n) (s : ℕ → M)

def pair (i : ℕ) := (simple n i, s i)

variable {n s}

theorem Relations.paired (hs : Relations s n) : Relations (pair n s) n where
  invol i hi hn := Prod.ext ((relations n).invol i hi hn) (hs.invol i hi hn)
  apart i j hi hij hj :=
    Prod.ext ((relations n).apart i j hi hij hj) (hs.apart i j hi hij hj)
  braid i hi hn := Prod.ext ((relations n).braid i hi hn) (hs.braid i hi hn)

def Small (m : ℕ) (g : Sn n) : Prop := ∀ t, m < t → Perm.ofSubtype g t = t

theorem Word.small {z : Sn n × M} (h : Word (pair n s) m z) (hm : m ≤ n) :
    Small m z.1 := by
  intro t ht
  induction h with
  | nil => simp
  | @cons i x lo hi _ ih =>
    change Perm.ofSubtype (simple n i * x.1) t = t
    rw [map_mul, Perm.mul_apply, ih, simple_val lo (hi.trans_le hm), swap_apply_def]
    split_ifs <;> omega

theorem run_sends (s : ℕ → M) (hj : 1 ≤ j) (hn : j+k ≤ n) :
    Perm.ofSubtype (run (pair n s) j k).1 (j+k) = j := by
  induction k generalizing j with
  | zero => simp [run]
  | succ k ih =>
    rw [run, Prod.fst_mul, map_mul, Perm.mul_apply, show j+k.succ = j+1+k by omega,
      ih (by omega) (by omega)]
    change Perm.ofSubtype (simple n j) _ = _
    rw [simple_val hj (by omega), swap_apply_right]

theorem Small.mul {g h : Sn n} (hg : Small m g) (hh : Small m h) : Small m (g*h) := by
  intro t ht
  rw [map_mul, Perm.mul_apply, hh t ht, hg t ht]

theorem Small.inv {g : Sn n} (hg : Small m g) : Small m g⁻¹ := by
  intro t ht
  rw [map_inv]
  apply (Perm.ofSubtype g).injective
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg t ht]

theorem Small.image {g : Sn n} (hg : Small m g) (hi : 1 ≤ i) (him : i ≤ m) :
    1 ≤ Perm.ofSubtype g i ∧ Perm.ofSubtype g i ≤ m := by
  have h0 : Perm.ofSubtype g 0 = 0 :=
    Perm.ofSubtype_apply_of_not_mem g (by simp)
  constructor
  · by_contra! h
    have hs := (Perm.ofSubtype g).injective ((show Perm.ofSubtype g i = 0 by omega).trans h0.symm)
    omega
  · by_contra! h
    have := (Perm.ofSubtype g).injective (hg _ h)
    omega

end Adjacent

end LieVertices

end
end CommutingLifts
