module

public import CommutingLifts.LieVerticesCycleCountWeight
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Admissible orbits and their possible stabilizer orders
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin Higher MulAction
open scoped Classical

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {τ : Representation R (Sn n) M} (b : Monomial τ X)
variable {K : Type} [Field K] [Algebra R K] {ξ : K}

def Admissible (ξ : K) (o : Orbit n X) : Prop :=
  algebraMap R K (weight b o : R) = ξ ^ len o

abbrev Good (ξ : K) := {o : Orbit n X // Admissible b ξ o}

def count [Fintype X] (ξ : K) : ℕ := Fintype.card (Good b ξ)

theorem admissible_at (x : X) (ξ : K) :
    Admissible b ξ (orbitOf n x) ↔
      algebraMap R K (b.c (Cyc^period Cyc x) x : R) = ξ ^ period Cyc x := by
  rw [Admissible,weight_at,len_at]

theorem return_root (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) (o : Orbit n X) :
    IsPrimitiveRoot (ξ ^ len o) (mult o) := by
  constructor
  · rw [← pow_mul,len_mul hn,hξ.pow_eq_one]
  intro m hm
  rw [← pow_mul,hξ.pow_eq_one_iff_dvd] at hm
  rw [← Nat.mul_dvd_mul_iff_left (len_pos hn o),len_mul hn]
  exact hm

theorem admissible_order (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) {o : Orbit n X}
    (ha : Admissible b ξ o) : IsPrimitiveRoot (algebraMap R K (weight b o : R)) (mult o) := by
  rw [show algebraMap R K (weight b o : R) = ξ ^ len o from ha]
  exact return_root hn hξ o

theorem admissible_divides (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    {m : ℕ} (hc : ∀ g x, (b.c g x)^m = 1) {o : Orbit n X}
    (ha : Admissible b ξ o) : mult o ∣ m := by
  rw [← (admissible_order b hn hξ ha).pow_eq_one_iff_dvd,
    ← map_pow,← Units.val_pow_eq_pow_val,weight,hc,Units.val_one,map_one]

theorem admissible_change {N : Type} [AddCommGroup N] [Module K N]
    {ρ : Representation K (Sn n) N} (bK : Monomial ρ X)
    (hc : ∀ g x, algebraMap R K (b.c g x : R) = (bK.c g x : K)) (o : Orbit n X) :
    Admissible b ξ o ↔ (weight bK o : K) = ξ^len o := by
  rw [Admissible,weight,weight,hc]

end
end CommutingLifts.LieVertices.CycleCount
