import BlockEntropy
import Mathlib.Algebra.BigOperators.Intervals

/-!
The cross information of two arrays is the mixed finite difference
of the entropy of their two prefixes. The record at index u is
the new letter between prefix lengths u and u+1.
-/

noncomputable section
namespace FlagRecovery.Lag
open Finset PadicOverlap PadicOverlap.Law DiagonalDimension Block
open scoped Classical

abbrev Grid := ℕ → ℕ → ℝ

def flip (h : Grid) : Grid := fun j i => h i j
def dx (h : Grid) : Grid := fun i j => h (i+1) j - h i j
def cross (h : Grid) : Grid := fun i j => dx h i j - dx h i (j+1)
def Positive (h : Grid) := ∀ i j, 0 ≤ cross h i j

theorem cross_flip (h : Grid) (i j : ℕ) :
    cross (flip h) j i = cross h i j := by
  simp only [cross,flip,dx]
  ring

theorem Positive.flip {h : Grid} (p : Positive h) : Positive (Lag.flip h) := by
  intro j i
  rw [cross_flip]
  exact p i j

theorem row (h : Grid) (i n : ℕ) :
    (∑ j ∈ range n, cross h i j) = dx h i 0 - dx h i n :=
  sum_range_sub' (dx h i) n

theorem band (h : Grid) (i : ℕ) {m n : ℕ} (mn : m ≤ n) :
    (∑ j ∈ Ico m n, cross h i j) = dx h i m - dx h i n := by
  rw [sum_Ico_eq_sub _ mn,row,row]
  ring

theorem Positive.decreasing {h : Grid} (p : Positive h) (i : ℕ) :
    Antitone (dx h i) := by
  intro a b ab
  have nn := sum_nonneg (s := Ico a b) (fun j _ => p i j)
  rwa [band h i ab,sub_nonneg] at nn

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω) (key : Ω → K)
  (x : ℕ → Ω → X) (y : ℕ → Ω → Y)

def pair (i j : ℕ) := finer (finer key (records x i)) (records y j)

def entropy : Grid := fun i j => μ.H (pair key x y i j)

theorem bit (i j : ℕ) :
    dx (entropy μ key x y) i j = CE μ (pair key x y i j) (x i) := by
  unfold dx entropy CE
  congr 1
  refine μ.H_congr ?_
  intro a b
  simp only [pair,finer,Prod.mk.injEq,records,List.cons.injEq]
  tauto

theorem nonneg (i j : ℕ) : 0 ≤ dx (entropy μ key x y) i j := by
  rw [bit]
  exact sub_nonneg.mpr (H_pair_ge _ _ _)

theorem valid : Positive (entropy μ key x y) := by
  intro i j
  unfold cross
  rw [sub_nonneg,bit,bit]
  refine CE_coarse μ (pair key x y i (j+1)) (pair key x y i j) (x i) ?_
  intro a b
  simp only [pair,finer,Prod.mk.injEq,records,List.cons.injEq]
  tauto

theorem flip_entropy :
    flip (entropy μ key x y) = entropy μ key y x := by
  funext i j
  refine μ.H_congr ?_
  intro a b
  simp only [pair,finer,Prod.mk.injEq]
  tauto

end FlagRecovery.Lag
