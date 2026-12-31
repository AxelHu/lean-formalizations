module

public import CommutingLifts.LieVerticesHigherDelta

/-!
# Coordinates for the normalized homogeneous resolution
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def flat {I J : Type} (R : Type) [CommRing R] [Module R A] :
    (I → J → A) →ₗ[R] (I × J → A) where
  toFun v p := v p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nest {I J : Type} (R : Type) [CommRing R] [Module R A] :
    (I × J → A) →ₗ[R] (I → J → A) where
  toFun v i j := v (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Standard

def ix (G : Type) [Group G] : ℕ → Type
  | 0 => Empty
  | 1 => Unit
  | n+2 => ix G (n+1) × Off G

instance finiteIx [Finite G] (n : ℕ) : Finite (ix G n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ n ih =>
    cases n with
    | zero => exact inferInstanceAs (Finite Unit)
    | succ n => exact inferInstanceAs (Finite (ix G (n+1) × Off G))

def diff (R G : Type) [CommRing R] [Group G] :
    ∀ n {A : Type} [AddCommGroup A] [Module R A],
      Rep R G A → (ix G n → A) →ₗ[R] (ix G (n+1) → A)
  | 0, _, _, _, _ => 0
  | 1, _, _, _, ρ => (flat R).comp (post (delta ρ))
  | n+2, _, _, _, ρ => (flat R).comp ((diff R G (n+1) (shift ρ)).comp (nest R))

theorem first (ρ : Rep R G A) (x : ix G 1 → A) :
    diff R G 1 ρ x = 0 ↔ Fixed ρ (x ()) := by
  constructor
  · intro h
    exact (delta_zero ρ _).mp (funext fun t => congrFun h ((),t))
  · intro h
    have hd : post (delta ρ) x = 0 := funext fun () => (delta_zero ρ _).mpr h
    change flat R (post (delta ρ) x) = 0
    rw [hd,map_zero]

theorem step (n : ℕ) (ρ : Rep R G A) (x : ix G (n+2) → A) :
    diff R G (n+2) ρ x = flat R (diff R G (n+1) (shift ρ) (nest R x)) := rfl

theorem square (n : ℕ) (ρ : Rep R G A) (x : ix G n → A) :
    diff R G (n+1) ρ (diff R G n ρ x) = 0 := by
  induction n generalizing A with
  | zero => exact map_zero _
  | succ n ih =>
    rw [step]
    cases n with
    | zero =>
      have h : diff R G 1 (shift ρ) (nest R (diff R G 1 ρ x)) = 0 :=
        (first _ _).mpr (delta_fixed ρ (x ()))
      rw [h,map_zero]
      rfl
    | succ n =>
      change flat R (diff R G (n+2) (shift ρ) (diff R G (n+1) (shift ρ) (nest R x))) = 0
      rw [ih,map_zero]

theorem natural (n : ℕ) (ρ : Rep R G A) (σ : Rep R G M) (f : A →ₗ[R] M)
    (hf : Equivariant ρ σ f) (x : ix G n → A) :
    diff R G n σ (post f x) = post f (diff R G n ρ x) := by
  induction n generalizing A M with
  | zero => exact (map_zero _).symm
  | succ n ih =>
    cases n with
    | zero => exact funext fun t => congrFun (delta_post ρ σ f hf (x t.1)) t.2
    | succ n =>
      rw [step,step]
      exact congrArg (flat R) (ih (shift ρ) (shift σ) (post f) (post_move ρ σ f hf) (nest R x))

def model (R G : Type) [CommRing R] [Group G] : Model R G where
  idx := ix G
  empty := inferInstanceAs (IsEmpty Empty)
  pt := ()
  unique i := by cases i; rfl
  d ρ n := diff R G n ρ
  square ρ n := square n ρ
  natural ρ σ f hf n := natural n ρ σ f hf
  start := first

end Standard

end
end CommutingLifts.LieVertices.Higher
