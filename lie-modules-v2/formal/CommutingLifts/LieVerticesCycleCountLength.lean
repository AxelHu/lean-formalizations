module

public import CommutingLifts.LieVerticesCycleCountOrbit

/-!
# Finite orbit coordinate charts and exact return periods
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin MulAction
open scoped Classical

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n

theorem returns (o : Orbit n X) : Cyc^len o • o.out = o.out := pow_period_smul _ _

theorem minimal (o : Orbit n X) {i : ℕ} (hi : 0 < i) (hlt : i < len o) :
    Cyc^i • o.out ≠ o.out := by
  intro h
  exact hlt.not_ge (Nat.le_of_dvd hi (pow_smul_eq_iff_period_dvd.mp h))

theorem power_injective (o : Orbit n X) :
    Function.Injective (fun i : Fin (len o) => Cyc^i.val • o.out) := by
  intro i j h
  apply Fin.ext
  apply Function.iterate_injOn_Iio_minimalPeriod (f := (Cyc • ·)) (x := o.out) i.isLt j.isLt
  change (Cyc • ·)^[i.val] o.out = (Cyc • ·)^[j.val] o.out
  rwa [smul_iterate_apply,smul_iterate_apply]

theorem hit_orbit (hn : 1 ≤ n) (o : Orbit n X) (x : X) (hx : orbitOf n x = o) :
    ∃ i : Fin (len o), Cyc^i.val • o.out = x := by
  obtain ⟨j,hj⟩ := orbit_eq.mp (hx.trans (orbit_out _).symm)
  exact ⟨⟨j % len o,Nat.mod_lt _ (len_pos hn o)⟩,(pow_mod_period_smul j).trans hj⟩

/-- Each orbit is indexed exactly once by the powers below the first return. -/
def orbitEquiv (hn : 1 ≤ n) (o : Orbit n X) : Fin (len o) ≃ o.orbit :=
  Equiv.ofBijective
    (fun i => ⟨Cyc^i.val • o.out,orbitRel.Quotient.mem_orbit.mpr
      ((orbit_power _ _).trans (orbit_out _))⟩) (by
    constructor
    · intro i j h
      exact power_injective o (congrArg Subtype.val h)
    intro x
    obtain ⟨i,hi⟩ := hit_orbit hn o x.val (orbitRel.Quotient.mem_orbit.mp x.property)
    exact ⟨i,Subtype.ext hi⟩)

theorem len_card (hn : 1 ≤ n) (o : Orbit n X) : len o = Nat.card o.orbit :=
  (Nat.card_fin _).symm.trans (Nat.card_congr (orbitEquiv hn o))

theorem mult_dvd (hn : 1 ≤ n) (o : Orbit n X) : mult o ∣ n :=
  ⟨len o,by rw [mul_comm,len_mul hn]⟩

theorem mult_pos (hn : 1 ≤ n) (o : Orbit n X) : 0 < mult o :=
  Nat.pos_of_dvd_of_pos (mult_dvd hn o) hn

end
end CommutingLifts.LieVertices.CycleCount
