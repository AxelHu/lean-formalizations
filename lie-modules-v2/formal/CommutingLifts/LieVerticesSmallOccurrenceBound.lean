module

public import CommutingLifts.LieVerticesSmallProjectiveCount
public import CommutingLifts.LieVerticesSmallLocalBound
public import CommutingLifts.LieVerticesSmallWeylDivisor

/-!
# A uniform bound on each rank row of the Lie ideal

Compare the matching bound with the Weyl order, retaining the
p-part of the symmetric-group factor. The powers from the
transversals and from the building cancel. The estimate counts
occurrences, without identifying the local representation.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual Module

namespace Bounds

variable {K ι : Type} [Field K] [Fintype ι] {n p t : ℕ}
    [Fact p.Prime] [CharP K p] {P : Subgroup (Sn n)}

theorem stair_power (p a : ℕ) : ∃ b, stair p a = p^b := by
  induction a with
  | zero => exact ⟨0,by rw [stair,pow_zero]⟩
  | succ a ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨a+b,by rw [stair,hb,pow_add]⟩

theorem row_size (D : Parts K (Sn n) (lie K n) ι)
    (grp : IsPGroup p P) (hn : 1 ≤ n) {k : ℕ} (hk : p^k ∣ Nat.card (Weyl P)) :
    p^k * Fintype.card (D.Occurs P) ≤ finrank K (localRep K grp).asModule := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  obtain ⟨c⟩ := lie_model K grp hn
  let : FiniteDimensional K (localRep K grp).asModule :=
    Module.Finite.of_injective (localRep K grp).asModuleEquiv.toLinearMap
      (localRep K grp).asModuleEquiv.injective
  obtain ⟨κ,fκ,⟨s⟩⟩ := c.refinement D
  rw [← Fintype.card_congr (c.occurrences D s)]
  exact projective_count (c.actualParts D s) hk

theorem occurrence_bound (D : Parts K (Sn n) (lie K n) ι)
    (grp : IsPGroup p P) (hn : 1 ≤ n) (hs : Supported P (Letter n) p)
    (ht : Nat.card (Index P (Letter n)) = t) :
    p ^ (t.factorial.factorization p) * Fintype.card (D.Occurs P) ≤ (t-1).factorial := by
  have hp : p.Prime := Fact.out
  obtain ⟨a,ha⟩ := grp.exists_card_eq
  obtain ⟨b,hb⟩ := stair_power p a
  have hd := weyl_divisor hn hs ha
  have hr := local_bound grp K hn hs ha
  rw [ht,ha,hb,← mul_assoc,← pow_mul,← pow_add] at hd
  rw [ht,ha,hb,← pow_mul] at hr
  have hq : p ^ (t.factorial.factorization p) ∣ t.factorial :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr le_rfl
  have hd' := (mul_dvd_mul_left _ hq).trans hd
  rw [← pow_add] at hd'
  have he := (row_size D grp hn hd').trans hr
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos (b+a*(t-1)))
  rw [← mul_assoc,← pow_add]
  refine he.trans_eq ?_
  rw [pow_add]
  ac_rfl

end Bounds

end
end CommutingLifts.LieVertices.Small
