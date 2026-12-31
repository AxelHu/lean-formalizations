import WordComponents.Filter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Two independent bits per symbol. Subtracting the common translation
and dividing by two do not change the word equality relation. -/

noncomputable section
namespace WordComponents
open Polynomial
open scoped Polynomial

variable {m n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev PairWord (n : ℕ) := Bits n × Bits n
abbrev Region := Set (ℝ × ℝ)

def bit (b : Bool) : ℤ := if b then 1 else 0
def bitsPoly (w : Bits n) : ℤ[X] := ∑ i, C (bit (w i)) * X ^ i.val

def readAt (a t : ℝ) (w : PairWord n) : ℝ :=
  val (bitsPoly w.1) a + t * val (bitsPoly w.2) a

def observe (Z : Region) (w : PairWord n) (z : Z) := readAt z.val.1 z.val.2 w

def onQ (w : PairWord n) : ℤ[X] := bitsPoly w.1 + Q * bitsPoly w.2

def fullSet (u v : PairWord n) : Region :=
  {z | z.1 ∈ Set.Ioo 0 1 ∧ readAt z.1 z.2 u = readAt z.1 z.2 v}

def Whole (Z : Region) := ∃ (n : ℕ) (u v : PairWord n), u ≠ v ∧ Z = fullSet u v

@[simp] theorem bit_coeff (w : Bits n) (i : Fin n) :
    (bitsPoly w).coeff i.val = bit (w i) := by
  simp only [bitsPoly,finset_sum_coeff,C_mul_X_pow_eq_monomial]
  simp [coeff_monomial,Fin.val_inj]

theorem bit_high (w : Bits n) {i : ℕ} (h : n ≤ i) :
    (bitsPoly w).coeff i = 0 := by
  rw [bitsPoly,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [C_mul_X_pow_eq_monomial,coeff_monomial,if_neg (j.isLt.trans_le h).ne]

theorem bits_injective : Function.Injective (bitsPoly (n := n)) := by
  intro u v h
  funext i
  have he := congrArg (fun p : ℤ[X] => p.coeff i.val) h
  simp only [bit_coeff] at he
  cases h₁ : u i <;> cases h₂ : v i <;> simp_all [bit]

theorem small_bits (u v : Bits n) : Small (bitsPoly u - bitsPoly v) := by
  intro i
  rw [coeff_sub]
  by_cases h : i < n
  · let j : Fin n := ⟨i,h⟩
    rw [show i = j.val from rfl,bit_coeff,bit_coeff]
    unfold bit
    split_ifs <;> norm_num
  · simp [bit_high _ (Nat.le_of_not_lt h)]

theorem point_Q (x : ℝ) (w : PairWord n) :
    readAt x (val Q x) w = val (onQ w) x := by
  simp [val,onQ,readAt]

theorem append_poly (u : Bits m) (v : Bits n) :
    bitsPoly (Fin.append u v) = bitsPoly u + X^m * bitsPoly v := by
  rw [bitsPoly,Fin.sum_univ_add,bitsPoly,bitsPoly,Finset.mul_sum]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

def cat (u : PairWord m) (v : PairWord n) : PairWord (m+n) :=
  (Fin.append u.1 v.1,Fin.append u.2 v.2)

theorem cat_read (x y : ℝ) (u : PairWord m) (v : PairWord n) :
    readAt x y (cat u v) = readAt x y u + x^m * readAt x y v := by
  simp only [readAt,cat,append_poly,val,map_add,map_mul,map_pow,aeval_X]
  ring

theorem cat_Q (u : PairWord m) (v : PairWord n) :
    onQ (cat u v) = onQ u + X^m * onQ v := by
  simp only [onQ,cat,append_poly]
  ring

end WordComponents
