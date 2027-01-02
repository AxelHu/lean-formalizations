module
public import TriplePrice.FixedCorrection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


variable {J : Type*} {t : Finset J} {x y : J → R} {h : J → ℝ} {d : ℝ}

theorem Level.mixed_product (H : Level R) (hd : 0 ≤ d)
    (hx : ∀ i ∈ t, H.ok (x i) (h i))
    (hy : ∀ i ∈ t, H.ok (y i - x i) (h i+d)) :
    H.ok ((∏ i ∈ t, y i) - ∏ i ∈ t, x i) ((∑ i ∈ t, h i)+d) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.zero d
  | insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have hi₁ := hx i (mem_insert_self ..)
    have hi₂ := hy i (mem_insert_self ..)
    have ht₁ (j) (hj : j ∈ t) := hx j (mem_insert_of_mem hj)
    have ht₂ (j) (hj : j ∈ t) := hy j (mem_insert_of_mem hj)
    have hu := H.add (H.mono hi₂ (le_add_of_nonneg_right hd)) hi₁
    rw [sub_add_cancel] at hu
    have hv := H.times hi₂ (H.prod ht₁)
      (show h i + ∑ j ∈ t, h j + d ≤ h i + d + ∑ j ∈ t, h j by linarith)
    have hw := H.mul hu (ih ht₁ ht₂)
    rw [← add_assoc (h i)] at hw
    convert H.add hw hv using 1
    ring


theorem residue_count (K a d : ℕ) (hd : 0 < d) :
    K/d ≤ ((range K).filter fun j => j%d = a%d).card := by
  have hh : (range (K/d)).card ≤ ((range K).filter fun j => j%d = a%d).card := by
    apply card_le_card_of_injOn (fun i => a%d+i*d)
    · intro i hi
      have hi' := mem_range.mp hi
      have hq := (Nat.mul_le_mul_right d hi').trans (Nat.div_mul_le_self K d)
      rw [Nat.succ_mul] at hq
      refine mem_filter.mpr ⟨mem_range.mpr (by change a%d+i*d < K; have := Nat.mod_lt a hd;omega),?_⟩
      rw [Nat.add_mul_mod_self_right,Nat.mod_mod]
    intro i _ j _ he
    exact Nat.mul_right_cancel hd (Nat.add_left_cancel he)
  simpa using hh

/-- Moduli 1,p,... and successive differences of the cyclotomic levels
give the usual capped weights. No divisibility between moduli is needed. -/
structure Layers (J : Type*) where
  n : J → ℕ
  pos : ∀ i, 0 < n i
  h : J → ℝ
  nonneg : ∀ i, 0 ≤ h i

namespace Layers
variable [Fintype J] (L : Layers J)

def cost (j k : ℕ) := ∑ i, if j%L.n i = k%L.n i then L.h i else 0
def total (K : ℕ) := ∑ i, ((K/L.n i : ℕ) : ℝ)*L.h i
def cap := ∑ i, L.h i

theorem top (j k : ℕ) : L.cost j k ≤ L.cap := by
  apply sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  exact L.nonneg i

theorem lower (K k : ℕ) : L.total K ≤ ∑ j ∈ range K, L.cost j k := by
  unfold cost total
  rw [sum_comm (s := range K)]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast residue_count K k _ (L.pos i)) (L.nonneg i)

end Layers
end TriplePrice.Charged
