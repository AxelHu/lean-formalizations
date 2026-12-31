module
public import CommutingLifts.LieVerticesTateMonomial
public import CommutingLifts.LieVerticesCycleCountDifference

/-!
# Removing the p-primary part of all coefficients makes the localized cokernel torsion-free.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Higher Dynkin Smith
namespace TransferZero

variable {R M X : Type} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {n p m : ℕ} [Fact p.Prime] [Fintype X]
    [MulAction (Sn n) X] {ρ : Rep R (Sn n) M} (b : Monomial ρ X)
    {q : R} (hp : ¬IsUnit (p : R)) (hq : Factor p m q)
    (hn : 1 ≤ n) (hc : ∀ g x, (b.c g x)^m = 1)

variable [IsPrincipalIdealRing R]

open CycleCount

include b hp hn hc in
theorem no_torsion (hd : ¬ p ∣ m) :
    Submodule.torsion R (M ⧸ (ρ.asAlgebraHom (element R n)).range) = ⊥ := by
  have h : Factor p m (1 : R) := fun h => (hd h).elim
  have hf := local_type b hp h hn hc
  apply eq_bot_iff.mpr
  intro x hx
  have e := hf.killed (dvd_refl _) ⟨x,hx⟩
  rw [one_smul] at e
  change x = 0
  exact congrArg Subtype.val e

include b hp hn hc in
theorem stripped_free (hm : m ≠ 0) :
    Submodule.torsion R
      (M ⧸ ((poweredRep b (stripExponent p m)).asAlgebraHom (element R n)).range) = ⊥ := by
  have h := (Fact.out : p.Prime).coprime_iff_not_dvd.mp (complement_coprime Fact.out hm)
  exact no_torsion (stripped b p m) hp hn (stripped_power b p hm hc) h

end TransferZero

end LieVertices

end
end CommutingLifts
