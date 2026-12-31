module

public import CommutingLifts.LieVerticesHigherShiftFibre

/-!
# The periodic model for a cyclic group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B A M : Type} [CommRing R] [Group B] [Fintype B]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]

namespace Cyclic

variable (s : B) (hs : Generates s)

def extended (ρ : Rep R B A) : Rep R (Unit × B) A :=
  ρ.comp (MonoidHom.snd Unit B)

def odd (n : ℕ) : Bool := decide (n % 2 = 1)

theorem odd_succ (n : ℕ) : odd (n+1) = !(odd n) := by
  simp only [odd]
  by_cases h : n % 2 = 1
  · simp [h,show (n+1)%2 ≠ 1 by omega]
  simp [h,show (n+1)%2 = 1 by omega]

def ix : ℕ → Type
  | 0 => Empty
  | _+1 => Unit

def d (ρ : Rep R B A) : ∀ n, (ix n → A) →ₗ[R] (ix (n+1) → A)
  | 0 => 0
  | n+1 => post (period (extended ρ) s (odd n))

theorem d_apply (ρ : Rep R B A) (n : ℕ) (x : ix (n+1) → A) :
    d s ρ (n+1) x () = period (extended ρ) s (odd n) (x ()) := rfl

include hs in
theorem one (ρ : Rep R B A) (x : ix 1 → A) :
    d s ρ 1 x = 0 ↔ Fixed ρ (x ()) := by
  constructor
  · intro h
    exact generator_fixed (extended ρ) hs (x := x ()) (sub_eq_zero.mp (congrFun h ()))
  · intro h
    exact funext fun () => sub_eq_zero.mpr (h s)

theorem square (ρ : Rep R B A) (n : ℕ) (x : ix n → A) :
    d s ρ (n+1) (d s ρ n x) = 0 := by
  cases n with
  | zero => exact map_zero _
  | succ n =>
    funext i
    cases i
    rw [d_apply,d_apply,odd_succ]
    exact period_square _ _ _ _

theorem natural (ρ : Rep R B A) (σ : Rep R B M) (f : A →ₗ[R] M) (hf : Equivariant ρ σ f)
    (n : ℕ) (x : ix n → A) :
    d s σ n (post f x) = post f (d s ρ n x) := by
  cases n with
  | zero => exact (map_zero _).symm
  | succ n =>
    exact funext fun () => (period_natural s (extended ρ) (extended σ) f
      (fun g => hf g.2) (odd n) (x ())).symm

def model (R : Type) [CommRing R] (s : B) (hs : Generates s) : Model R B where
  idx := ix
  pt := ()
  empty := inferInstanceAs (IsEmpty Empty)
  unique i := by cases i; rfl
  d := d s
  square := square s
  natural := natural s
  start := one s hs

end Cyclic

end
end CommutingLifts.LieVertices.Higher
