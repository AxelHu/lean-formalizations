module

public import CommutingLifts.LieVerticesHigherPeriodic

/-!
# The nontrivial character line and its actual annihilator
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B : Type} [CommRing R] [IsDomain R] [Group B] [Fintype B]

namespace Character

variable (χ : B →* Rˣ) (s : B)

def line : Rep R B R where
  toFun g := (χ g : R) • LinearMap.id
  map_one' := by rw [map_one,Units.val_one,one_smul]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change (χ (g*h) : R) * x = (χ g : R) * ((χ h : R) * x)
    rw [map_mul,Units.val_mul,mul_assoc]

def q := 1 - (χ s : R)

variable (hs : Generates s) (hn : χ s ≠ 1)

include hn in
omit [IsDomain R] [Fintype B] in
theorem nonzero : q χ s ≠ 0 :=
  sub_ne_zero.mpr fun h => hn (Units.ext h.symm)

include hn in
theorem sum_zero : ∑ b, (χ b : R) = 0 := by
  apply mul_left_cancel₀ (nonzero χ s hn)
  rw [mul_zero,q,sub_mul,one_mul,mul_sum]
  exact sub_eq_zero.mpr (by
    simpa only [Equiv.coe_mulLeft,map_mul,Units.val_mul] using
      (Equiv.sum_comp (Equiv.mulLeft s) (fun b => (χ b : R))).symm)

include hs in
omit [IsDomain R] [Fintype B] in
theorem q_divides (b : B) : q χ s ∣ 1 - (χ b : R) := by
  obtain ⟨n,rfl⟩ := hs b
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,map_mul,Units.val_mul]
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + (χ (s^n) : R),?_⟩
    rw [mul_add,← hz,q]
    ring

include hs hn in
theorem divides : q χ s ∣ (Fintype.card B : R) := by
  have h := Finset.dvd_sum (s := (univ : Finset B))
    (f := fun b => 1 - (χ b : R)) (fun b _ => q_divides χ s hs b)
  simpa [sum_sub_distrib,sum_zero χ s hn] using h

include hn in
theorem norm_zero (x : R) :
    period (Cyclic.extended (line χ)) s true x = 0 := by
  rw [norm]
  change ∑ b, (χ b : R) * x = 0
  rw [← sum_mul,sum_zero χ s hn,zero_mul]

omit [IsDomain R] in
theorem difference_q (x : R) :
    period (Cyclic.extended (line χ)) s false x = -(q χ s * x) := by
  change (χ s : R) * x - x = -((1 - (χ s : R)) * x)
  ring

end Character

end
end CommutingLifts.LieVertices.Higher
