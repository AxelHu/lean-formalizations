module

public import CommutingLifts.LieVerticesHigherFirstCohomology

/-!
# Annihilation passes up from a subgroup with a single index factor
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

theorem order_dvd [Fintype G] (ρ : Rep R G A) (n : ℕ) :
    AddMonoid.exponent (GroupH ρ (n+1)) ∣ Fintype.card G :=
  AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (order_killed ρ n)

theorem index_bound [Fintype G] (ρ : Rep R G A) (P : Subgroup G) (n p : ℕ)
    (h : ∀ y : GroupH (Norms.sub ρ P) n, p • y = 0) :
    AddMonoid.exponent (GroupH ρ n) ∣ p * P.index := by
  let C := Standard.model R G
  let f := C.onGroup _ n (Transfer.diagonal_move ρ P)
  let r := C.onGroup _ n (Transfer.total_move ρ P)
  apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
  intro x
  have he : r (f x) = P.index • x :=
    (C.onGroup_scale _ n (Transfer.diagonal_move ρ P) _
      (Transfer.total_move ρ P) _ (Transfer.scaled ρ P) x).trans
      (Nat.cast_smul_eq_nsmul R _ _)
  let e := Shapiro.iso n (Norms.sub ρ P)
  rw [mul_smul,← he,← map_nsmul]
  have hz : p • f x = 0 := e.injective (by rw [map_nsmul,h,map_zero])
  rw [hz,map_zero]

namespace PrimeLine

abbrev B (p : ℕ) := Multiplicative (ZMod p)

variable (p : ℕ) [NeZero p]

def s : B p := Multiplicative.ofAdd 1

theorem card : Fintype.card (B p) = p :=
  (Fintype.card_multiplicative _).trans (ZMod.card p)

theorem generates : Generates (s p) := by
  intro x
  have he (n : ℕ) : s p ^ n = Multiplicative.ofAdd (n : ZMod p) := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero]; rfl
    | succ n h => rw [pow_succ,h,Nat.cast_succ]; rfl
  exact ⟨x.toAdd.val,(he _).trans (congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _))⟩

end PrimeLine

end
end CommutingLifts.LieVertices.Higher
