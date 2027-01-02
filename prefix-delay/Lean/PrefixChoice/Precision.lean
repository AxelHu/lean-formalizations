module
public import PrefixChoice.Minor
public import Mathlib.Algebra.Field.ZMod

/-!
# Support at the precision of a scalar diagonal

Zeroing entries individually at the next precision preserves full
rank over the rationals. We use only integer determinants here.
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset Matrix
open scoped Classical

variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X]
variable {p : ℕ} [Fact p.Prime] {c : ℤ} {v : ℕ}

theorem det_unit_layer (hc : (c : ZMod p) ≠ 0) (A : Matrix Y Y ℤ)
    (ha : ∀ y z, (p : ℤ)^(v+1) ∣
      A y z - (if y = z then (p : ℤ)^v * c else 0)) :
    A.det ≠ 0 := by
  choose H hH using ha
  let B : Matrix Y Y ℤ := Matrix.of fun y z =>
    (if y = z then c else 0) + (p : ℤ) * H y z
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hm : φ.mapMatrix B = diagonal (fun _ => (c : ZMod p)) := by
    ext y z
    change ((B y z : ℤ) : ZMod p) = _
    by_cases he : y = z <;> simp [B,he]
  have hd : B.det ≠ 0 := by
    intro he
    have hz := φ.map_det B
    rw [he,map_zero,hm,det_diagonal,prod_const] at hz
    exact pow_ne_zero _ hc hz.symm
  have he : A = (p : ℤ)^v • B := by
    ext y z
    rw [Matrix.smul_apply,smul_eq_mul]
    have hij := sub_eq_iff_eq_add.mp (hH y z)
    rw [hij, pow_succ]
    simp only [B,of_apply,mul_add,mul_ite,mul_zero,mul_assoc,add_comm]
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [he,det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp)) hd

theorem precise_injection (hc : (c : ZMod p) ≠ 0)
    (a : Y → X → ℤ) (b : X → Y → ℤ)
    (h : ∀ y z, ∑ x, a y x * b x z = if y = z then (p : ℤ)^v * c else 0) :
    ∃ g : Y ↪ X, ∀ y, ¬ (p : ℤ)^(v+1) ∣ a y (g y) := by
  let a' (y : Y) (x : X) := if (p : ℤ)^(v+1) ∣ a y x then 0 else a y x
  have hn : (Matrix.of fun y z => ∑ x, a' y x * b x z).det ≠ 0 := by
    apply det_unit_layer (v := v) hc
    intro y z
    rw [of_apply,← h y z,← sum_sub_distrib]
    refine dvd_sum fun x _ => ?_
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    by_cases he : (p : ℤ)^(v+1) ∣ a y x <;> simp [a',he]
  obtain ⟨g,hg⟩ := support_injection a' b hn
  exact ⟨g,fun y he => hg y (ite_eq_left he)⟩

end PrefixChoice.Delay
