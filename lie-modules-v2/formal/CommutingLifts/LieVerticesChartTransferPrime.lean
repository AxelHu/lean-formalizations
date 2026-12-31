module

public import CommutingLifts.LieVerticesChartTransferLocal
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Coefficient properties at a prime of a characteristic-zero Dedekind domain
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

variable {R : Type} [CommRing R]

section
variable (S : Type) [CommRing S] [Algebra R S] (Q : Ideal R) [Q.IsPrime]
    [IsLocalization.AtPrime S Q] {p : ℕ}

/-- A prime lying under Q remains a nonunit in every model of R localized at Q. -/
theorem prime_nonunit (hQ : (p : R) ∈ Q) : ¬ IsUnit (p : S) := by
  rw [← map_natCast (algebraMap R S),IsLocalization.AtPrime.isUnit_to_map_iff S Q]
  exact fun h => (Ideal.mem_primeCompl_iff.mp h) hQ

variable [IsDomain R] [CharZero R] [Fact p.Prime]

include Q in
theorem prime_nonzero : (p : S) ≠ 0 := by
  let _ : CharZero S := charZero_of_injective_algebraMap
    (IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors)
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
end

theorem point_nonzero [CharZero R] (Q : Ideal R) {p : ℕ} [Fact p.Prime]
    (hQ : (p : R) ∈ Q) : Q ≠ ⊥ := by
  intro he
  rw [he,Ideal.mem_bot] at hQ
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hQ

/-- The nonzero prime above p furnishes the local PID structure. -/
theorem atPrime_dvr [IsDedekindDomain R] [CharZero R] (S : Type) [CommRing S]
    [IsDomain S] [Algebra R S] (Q : Ideal R) [Q.IsPrime] [IsLocalization.AtPrime S Q]
    {p : ℕ} [Fact p.Prime] (hQ : (p : R) ∈ Q) : IsDiscreteValuationRing S :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R (point_nonzero Q hQ) S

end
end CommutingLifts.LieVertices.ChartTransfer
