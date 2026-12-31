module

public import CommutingLifts.LieVerticesSmithUnitIndex
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.CharP.Algebra

/-!
# The actual coefficient ring at p

We record the characteristic and principal ideal property directly
from the localization universal properties. The restriction index
of any Sylow subgroup is a unit in this ring.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

def primeIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

variable (p : ℕ) [hp : Fact p.Prime]

instance prime_ideal : (primeIdeal p).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)

/-- The p-local integers, not the p-adic completion. -/
abbrev Zp := Localization.AtPrime (primeIdeal p)

theorem zp_charZero : CharZero (Zp p) :=
  charZero_of_injective_algebraMap
    (IsLocalization.injective (Zp p) (primeIdeal p).primeCompl_le_nonZeroDivisors)

theorem zp_pid : IsPrincipalIdealRing (Zp p) := by
  constructor
  intro I
  let i := algebraMap ℤ (Zp p)
  have he : Ideal.map i (I.comap i) = I := by
    refine le_antisymm Ideal.map_comap_le ?_
    intro z hz
    obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj (primeIdeal p).primeCompl z
    change z * i d.val = i b at hd
    have hb : b ∈ I.comap i := by
      change i b ∈ I
      rw [← hd]
      exact I.mul_mem_right _ hz
    exact (IsLocalization.mem_map_algebraMap_iff (primeIdeal p).primeCompl _).mpr
      ⟨⟨⟨b,hb⟩,d⟩,hd⟩
  rw [← he]
  exact Submodule.IsPrincipal.map_ringHom i (IsPrincipalIdealRing.principal _)

theorem zp_unit {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) : IsUnit (d : Zp p) := by
  have hm : d ∈ (primeIdeal p).primeCompl :=
    Ideal.mem_primeCompl_iff.mpr (mt Ideal.mem_span_singleton.mp hd)
  have hu := IsLocalization.map_units (Zp p)
    (show (primeIdeal p).primeCompl from ⟨d,hm⟩)
  change IsUnit (algebraMap ℤ (Zp p) d) at hu
  rwa [← map_intCast (algebraMap ℤ (Zp p)),Int.cast_id]

theorem sylow_index_unit {G : Type} [Group G] [Fintype G] (T : Sylow p G) :
    IsUnit (T.toSubgroup.index : Zp p) := by
  simpa only [Int.cast_natCast] using
    zp_unit p (mt Int.natCast_dvd_natCast.mp T.not_dvd_index)

end
end CommutingLifts.LieVertices.Smith
