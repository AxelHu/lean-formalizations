module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import TriplePrice.Pivots

/-!
# Multilinear rows and weighted inclusion rows

A translation of each individual factor leaves the row module unchanged.
This works over any commutative ring, on arbitrary slices, and on any
downward-closed set of rows.  Thus one may replace each occurrence of
the scalar c_i in a binary table by a divisibility factor c_i - 1.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Rows

open Finset

variable {I J R : Type*} [DecidableEq I] [CommRing R]

def row (f : I → J → R) (X : Finset I) (j : J) := ∏ i ∈ X, f i j

def generated (f : I → J → R) (D : Set (Finset I)) : Submodule R (J → R) :=
  Submodule.span R (row f '' D)

theorem translate_row (f : I → J → R) (b : I → R) (X : Finset I) :
    row (fun i j => f i j + b i) X =
      ∑ S ∈ X.powerset, (∏ i ∈ X \ S, b i) • row f S := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row]
  rw [Finset.prod_add (fun i => f i j) b]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem translate_le (f : I → J → R) (b : I → R) (D : Set (Finset I))
    (hD : ∀ X ∈ D, ∀ S, S ⊆ X → S ∈ D) :
    generated (fun i j => f i j + b i) D ≤ generated f D := by
  apply Submodule.span_le.mpr
  rintro x ⟨X,hX,rfl⟩
  rw [translate_row]
  apply Submodule.sum_mem
  intro S hS
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨S, hD X hX S (mem_powerset.mp hS), rfl⟩

theorem translate (f : I → J → R) (b : I → R) (D : Set (Finset I))
    (hD : ∀ X ∈ D, ∀ S, S ⊆ X → S ∈ D) :
    generated (fun i j => f i j + b i) D = generated f D := by
  apply le_antisymm (translate_le f b D hD)
  simpa using translate_le (fun i j => f i j + b i) (fun i => -b i) D hD

def inclusion (Y : J → Finset I) (c : I → R) (X : Finset I) (j : J) :=
  if X ⊆ Y j then ∏ i ∈ X, (c i - 1) else 0

theorem binary_rows (Y : J → Finset I) (c : I → R) (D : Set (Finset I))
    (hD : ∀ X ∈ D, ∀ S, S ⊆ X → S ∈ D) :
    generated (fun i j => if i ∈ Y j then c i else 1) D =
      Submodule.span R (inclusion Y c '' D) := by
  let f : I → J → R := fun i j => if i ∈ Y j then c i - 1 else 0
  have hp : (fun i j => if i ∈ Y j then c i else 1) = (fun i j => f i j + 1) := by
    funext i j
    by_cases hi : i ∈ Y j <;> simp [f, hi]
  have he : row f = inclusion Y c := by
    funext X j
    unfold inclusion row
    by_cases hx : X ⊆ Y j
    · rw [ite_eq_left hx]
      exact prod_congr rfl (fun i hi => ite_eq_left (hx hi))
    · rw [ite_eq_right hx]
      obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hx
      exact prod_eq_zero hi (ite_eq_right hj)
  rw [hp, translate f (fun _ => 1) D hD]
  unfold generated
  rw [he]

theorem walsh (Y : J → Finset I) :
    Submodule.span ℤ (Set.range fun X : Finset I =>
      fun j => (-1 : ℤ) ^ (X ∩ Y j).card) =
    Submodule.span ℤ (Set.range fun X : Finset I =>
      fun j => if X ⊆ Y j then (-2 : ℤ) ^ X.card else 0) := by
  have he := binary_rows Y (fun _ => (-1 : ℤ)) Set.univ
    (fun _ _ _ _ => Set.mem_univ _)
  have hr : row (fun i j => if i ∈ Y j then (-1 : ℤ) else 1) =
      (fun X j => (-1 : ℤ) ^ (X ∩ Y j).card) := by
    funext X j
    unfold row
    rw [prod_ite_mem X (Y j) (fun _ => (-1 : ℤ)), prod_const]
  have hi : inclusion Y (fun _ => (-1 : ℤ)) =
      (fun X j => if X ⊆ Y j then (-2 : ℤ) ^ X.card else 0) := by
    funext X j
    unfold inclusion
    rw [prod_const]
    rfl
  unfold generated at he
  rw [hr, hi, Set.image_univ, Set.image_univ] at he
  exact he

end TriplePrice.Rows
