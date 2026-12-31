module
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stable powers in finite dimensional algebras, their quotients and fixed rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

variable {A B : Type*} [Ring A] [Ring B]

/-- An inverse on the stable image, extended by zero. Its uniqueness will
let us take fixed points without any scalar linearity hypothesis. -/
structure StableInverse (a y : A) : Prop where
  left : y * a * a = a
  right : a * a * y = a
  cut : y * a * y = y

namespace StableInverse

variable {a y z : A}

theorem match_left (hy : StableInverse a y) (hz : StableInverse a z) : y * a = a * z := by
  calc
    _ = y * (a * a * z) := by rw [hz.right]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hy.left]

theorem unique (hy : StableInverse a y) (hz : StableInverse a z) : y = z := by
  have he : y * a = z * a := (hy.match_left hz).trans (hz.match_left hz).symm
  have hf : a * y = a * z := (hy.match_left hy).symm.trans (hy.match_left hz)
  calc
    _ = y * a * y := hy.cut.symm
    _ = _ := by rw [he, mul_assoc, hf, ← mul_assoc, hz.cut]

theorem map (hy : StableInverse a y) (b : A →+* B) : StableInverse (b a) (b y) :=
  ⟨by rw [← map_mul, ← map_mul, hy.left], by rw [← map_mul, ← map_mul, hy.right],
   by rw [← map_mul, ← map_mul, hy.cut]⟩

theorem projector (hy : StableInverse a y) : IsIdempotentElem (y * a) := by
  show y * a * (y * a) = y * a
  rw [← mul_assoc, hy.cut]

theorem of_two_sided {l r : A} (hl : l * (a * a) = a) (hr : a * a * r = a) :
    StableInverse a (l * a * r) := by
  have he : l * a = a * r := by
    calc
      _ = l * (a * a * r) := by rw [hr]
      _ = _ := by rw [← mul_assoc, hl]
  have h₁ : l * a * a = a := by rw [mul_assoc, hl]
  have h₂ : a * r * a = a := by rw [← he, h₁]
  have h₃ : l * a * r * a = l * a := by rw [mul_assoc l a r, mul_assoc, h₂]
  refine ⟨by rw [h₃, h₁], ?_, ?_⟩
  · have h₄ : a * (l * a) = a := by rw [he, ← mul_assoc, hr]
    rw [mul_assoc, ← mul_assoc a (l * a), h₄, ← he, h₄]
  · rw [h₃, ← mul_assoc, he, ← mul_assoc, h₂]

end StableInverse

/-- Strong pi-regularity expressed using a group inverse for a positive power. -/
class StablePowers (A : Type*) [Ring A] : Prop where
  obtain_inverse : ∀ x : A, ∃ (n : ℕ) (y : A), StableInverse (x^(n+1)) y

namespace StablePowers

theorem quotient [StablePowers A] (b : A →+* B) (hb : Function.Surjective b) :
    StablePowers B := by
  constructor
  intro x
  obtain ⟨a, rfl⟩ := hb x
  obtain ⟨n, y, hy⟩ := obtain_inverse a
  exact ⟨n, b y, by rw [← map_pow]; exact hy.map b⟩

theorem fixed [StablePowers A] {ι : Type*} (S : Subring A) (ρ : ι → A →+* A)
    (h : ∀ a : A, a ∈ S ↔ ∀ i, ρ i a = a) : StablePowers S := by
  constructor
  intro x
  obtain ⟨n, y, hy⟩ := obtain_inverse x.val
  have hfix : y ∈ S := by
    refine (h y).mpr fun i => ?_
    have ht := hy.map (ρ i)
    rw [map_pow, (h _).mp x.property i] at ht
    exact ht.unique hy
  refine ⟨n, ⟨y, hfix⟩, ?_⟩
  exact ⟨Subtype.ext hy.left, Subtype.ext hy.right, Subtype.ext hy.cut⟩

variable (K : Type*) [Field K] [Algebra K A]

theorem left_iterate (x y : A) (n : ℕ) :
    (LinearMap.mulLeft K x ^ n : Module.End K A) y = x^n * y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply,
      pow_succ', mul_assoc]

theorem right_iterate (x y : A) (n : ℕ) :
    (LinearMap.mulRight K x ^ n : Module.End K A) y = y * x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulRight_apply,
      pow_succ, mul_assoc]

theorem artinian (A : Type*) [Ring A] [Algebra K A] [IsArtinian K A] :
    StablePowers A := by
  constructor
  intro x
  let L : Module.End K A := LinearMap.mulLeft K x
  let R : Module.End K A := LinearMap.mulRight K x
  obtain ⟨a, ha : ∀ n ≥ a, (L ^ a).range = (L ^ n).range⟩ := by
    simpa using IsArtinian.monotone_stabilizes L.iterateRange
  obtain ⟨b, hb : ∀ n ≥ b, (R ^ b).range = (R ^ n).range⟩ := by
    simpa using IsArtinian.monotone_stabilizes R.iterateRange
  let m := a + b + 1
  have hL := LinearMap.mem_range_self (L^m) (1 : A)
  have hR := LinearMap.mem_range_self (R^m) (1 : A)
  rw [← ha m (by unfold m; omega), ha (m+m) (by unfold m; omega)] at hL
  rw [← hb m (by unfold m; omega), hb (m+m) (by unfold m; omega)] at hR
  obtain ⟨r, hr⟩ := hL
  obtain ⟨l, hl⟩ := hR
  simp only [L, left_iterate, mul_one, pow_add x m m] at hr
  simp only [R, right_iterate, one_mul, pow_add x m m] at hl
  exact ⟨a+b, _, StableInverse.of_two_sided hl hr⟩

theorem finite_dimension (A : Type*) [Ring A] [Algebra K A] [FiniteDimensional K A] :
    StablePowers A := artinian K A

end StablePowers

end LieVertices

end
end CommutingLifts
