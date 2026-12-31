module
public import CommutingLifts.LieVerticesGreenLabel
public import CommutingLifts.LieVerticesCountingCoordinates
public import CommutingLifts.LieVerticesCountingRanks
public import CommutingLifts.LieVerticesSourceSize

/-!
# Size cancellation between the actual source and the coflag tensor factor.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
open Flags.Partition Flags.Partition.Normal
namespace Green
open scoped Flags.Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
open _root_.CommutingLifts.LieVertices.Regular

variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    {T : Type} [AddCommGroup T] [Module K T] [Module (MonoidAlgebra K (Sn t)) T]
    [IsScalarTower K (MonoidAlgebra K (Sn t)) T]

open Flags.Flat Flags.Flat.Shift

theorem size_prime (p k : ℕ) [hp : Fact p.Prime] : ¬ p ∣ size p k := by
  induction k with
  | zero => rw [Counting.size_zero]; exact hp.out.not_dvd_one
  | succ k ih =>
    rw [Counting.size_succ,hp.out.dvd_mul]
    rintro (h|h)
    · have hv : p ∣ p ^ (k+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
      have hz := Nat.dvd_sub hv h
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.out.pos)] at hz
      exact hp.out.not_dvd_one hz
    · exact ih h

variable [Fintype (Weyl P)]

include grp s in
theorem factor_size (hn : 1 ≤ n) :
    finrank K ((Counting.elementary s).affine K) * finrank K W = Nat.card (MulAut P) := by
  let S : Sylow p (MulAut P) := Classical.arbitrary _
  rw [upper_rank grp s K S hn,S.card_eq_multiplicity,
    (Counting.elementary s).dimension K,Counting.aut_count s rfl,
    Nat.factorization_mul (Counting.size_pos p _).ne' (pow_pos (Fact.out : p.Prime).pos _).ne',
    add_apply,Nat.factorization_eq_zero_of_not_dvd (size_prime p _),
    Nat.factorization_pow_self (Fact.out : p.Prime),zero_add]

end Green

end LieVertices

end
end CommutingLifts
