module
public import CommutingLifts.LieVerticesBitRanks

/-!
# Signed bit planes for ternary matrices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

abbrev Planes := ℕ × ℕ

def pos (a : Planes) := a.1 &&& (a.1 ^^^ a.2)
def neg (a : Planes) := a.2 &&& (a.1 ^^^ a.2)
def erase (a b : ℕ) := a ^^^ (a &&& b)

def signedSum (a b : Planes) : Planes :=
  (erase (pos a) (b.1 ^^^ b.2) ||| erase (pos b) (a.1 ^^^ a.2) ||| (neg a &&& neg b),
   erase (neg a) (b.1 ^^^ b.2) ||| erase (neg b) (a.1 ^^^ a.2) ||| (pos a &&& pos b))

def signedTerm (d k : ℕ) (a b : Planes) : Planes :=
  (outer d k a.1 b.1 ||| outer d k a.2 b.2, outer d k a.1 b.2 ||| outer d k a.2 b.1)

def ternary : Ops Planes where
  zero := (0,0)
  one d := (diag d,0)
  mask d m := (stripe (d+1) m,0)
  plus := signedSum
  neg a := (a.2,a.1)
  term := signedTerm

def trit (K : Type) [Field K] (a : Planes) (k : ℕ) :=
  digit K (a.1.testBit k) - digit K (a.2.testBit k)

theorem trit_term (K : Type) [Field K] {d : ℕ} (i j k : Fin d) (a b : Planes) :
    trit K (signedTerm d k.val a b) (i.val*d+j.val) =
      trit K a (i.val*d+k.val) * trit K b (k.val*d+j.val) := by
  simp only [trit, signedTerm, Nat.testBit_or, outer_bit]
  cases a.1.testBit (i.val*d+k.val) <;> cases a.2.testBit (i.val*d+k.val) <;>
    cases b.1.testBit (k.val*d+j.val) <;> cases b.2.testBit (k.val*d+j.val) <;>
    simp [digit]

variable (K : Type) [Field K] [CharP K 3]

theorem trit_plus (a b : Planes) (k : ℕ) :
    trit K (signedSum a b) k = trit K a k + trit K b k := by
  have h := CharP.cast_eq_zero K 3
  norm_num at h
  simp only [trit, signedSum, erase, pos, neg, Nat.testBit_or, Nat.testBit_xor,
    Nat.testBit_and]
  cases a.1.testBit k <;> cases a.2.testBit k <;> cases b.1.testBit k <;>
    cases b.2.testBit k <;> simp [digit]
  · rw [← neg_add, eq_neg_iff_add_eq_zero]
    norm_num
    exact h
  · rw [neg_eq_iff_add_eq_zero]
    norm_num
    exact h

def trits (d : ℕ) : Realizes K ternary d where
  read a := Matrix.of fun i j => trit K a (i.val*d+j.val)
  zero := by ext; simp [ternary, trit]
  one := by
    ext i j
    have h := block_bits K d d i j
    simp only [block, Matrix.diagonal_apply, i.isLt, ite_true] at h
    rw [Matrix.one_apply]
    simp [ternary, trit, digit, diag]
    exact h
  mask m := by
    ext i j
    simp [ternary, trit, digit]
    exact block_bits K d m i j
  plus a b := by ext; exact trit_plus K a b _
  neg a := by ext; simp [ternary, trit]
  term i j k a b := trit_term K i j k a b

end Packed

end LieVertices

end
end CommutingLifts
