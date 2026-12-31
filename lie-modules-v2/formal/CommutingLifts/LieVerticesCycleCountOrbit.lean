module

public import CommutingLifts.LieVerticesKlyPeriod
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Cyclic orbits of the actual Dynkin permutation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin MulAction
open scoped Classical

abbrev Orbit (n : ℕ) (X : Type) [MulAction (Sn n) X] :=
  orbitRel.Quotient (Subgroup.zpowers (cycle n n)) X

def orbitOf (n : ℕ) {X : Type} [MulAction (Sn n) X] (x : X) : Orbit n X :=
  Quotient.mk _ x

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n

theorem orbit_out (o : Orbit n X) : orbitOf n o.out = o := Quotient.out_eq o

theorem orbit_eq {x y : X} : orbitOf n x = orbitOf n y ↔ ∃ i : ℕ, Cyc^i • y = x := by
  rw [orbitOf,orbitOf,Quotient.eq,orbitRel_apply]
  constructor
  · rintro ⟨⟨g,hg⟩,h⟩
    obtain ⟨i,rfl⟩ := (Submonoid.mem_powers_iff g Cyc).mp (mem_powers_iff_mem_zpowers.mpr hg)
    exact ⟨i,h⟩
  rintro ⟨i,rfl⟩
  exact ⟨⟨Cyc^i,Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩,rfl⟩

theorem orbit_power (x : X) (i : ℕ) : orbitOf n (Cyc^i • x) = orbitOf n x :=
  orbit_eq.mpr ⟨i,rfl⟩

theorem from_out (x : X) : ∃ i : ℕ, Cyc^i • (orbitOf n x).out = x :=
  orbit_eq.mp (orbit_out _).symm

def len (o : Orbit n X) : ℕ := period Cyc o.out

def mult (o : Orbit n X) : ℕ := n / len o

theorem periods (x : X) (i j : ℕ) : Cyc^j • (Cyc^i • x) = Cyc^i • x ↔ Cyc^j • x = x := by
  rw [← mul_smul,← pow_add,add_comm,pow_add,mul_smul,smul_left_cancel_iff]

theorem len_at (x : X) : len (orbitOf n x) = period Cyc x := by
  obtain ⟨i,h⟩ := from_out (n := n) x
  unfold len
  apply Nat.dvd_antisymm
  · rw [← pow_smul_eq_iff_period_dvd,← periods _ i,h,pow_period_smul]
  rw [← pow_smul_eq_iff_period_dvd]
  have h' := (periods (orbitOf n x).out i _).mpr (pow_period_smul Cyc _)
  rw [h] at h'
  exact h'

theorem len_dvd (hn : 1 ≤ n) (o : Orbit n X) : len o ∣ n := by
  rw [len,← pow_smul_eq_iff_period_dvd,Kly.full_period hn,one_smul]

theorem len_pos (hn : 1 ≤ n) (o : Orbit n X) : 0 < len o :=
  Nat.pos_of_dvd_of_pos (len_dvd hn o) hn

theorem len_mul (hn : 1 ≤ n) (o : Orbit n X) : len o * mult o = n :=
  Nat.mul_div_cancel' (len_dvd hn o)

end
end CommutingLifts.LieVertices.CycleCount
