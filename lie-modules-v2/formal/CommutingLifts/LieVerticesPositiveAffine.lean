module
public import CommutingLifts.LieVerticesPositiveCoefficients
public import CommutingLifts.LieVerticesCountingTables

/-!
# Genuine coefficients and an integral profile for every elementary abelian source
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open PowerSeries
namespace RankProfile
open Higher.Series

open Flags.Flat.Shift Counting

variable {G : Type} [Group G] [Fintype G]

def source (h : Source.Elementary G p) (R : Type) [CommRing R] [CharZero R]
    [IsDomain R] [IsPrincipalIdealRing R] :
    Plain (h.translation R) p (height p G) (p : R) := by
  have h' := (h.listed R).tower (s p) (generates p)
  rw [PrimeLine.card] at h'
  exact h'.some.plain (Nat.cast_ne_zero.mpr hp.out.ne_zero)

theorem elementary (p a : ℕ) [Fact p.Prime] : Source.Elementary (Coordinates p a) p :=
  ⟨mul_comm,coordinates_exponent p a⟩

theorem full (p a : ℕ) [h : Fact p.Prime] :
    contribution p a = positive (copies p a) ∧ copies p a 0 = count p a := by
  have eq : height p (Coordinates p a) = a := by
    rw [height,coordinates_card,Nat.log_pow h.out.one_lt]
  let l := source (elementary p a) ℤ
  have he : copies p (height p (Coordinates p a)) = l.f := funext (amounts l)
  have hc := (law_at l).1.trans (congrArg positive he.symm)
  have hi := initial l
  rw [eq] at hc hi
  exact ⟨hc,hi⟩

theorem read (p a s : ℕ) [Fact p.Prime] :
    coeff (s+1) (contribution p a) = (copies p a s : ℚ) := by
  rw [(full p a).1,read_positive]

def source_iso (h : Source.Elementary G p) (s : ℕ) :
    GroupH (h.translation ℤ) (s+1) ≃ₗ[ℤ]
      (Fin (copies p (height p G) s) → ZMod p) :=
  (law_iso s (source h ℤ)).trans (LinearEquiv.piCongrRight fun _ => Residue.integer p)

def local_iso (h : Source.Elementary G p) (s : ℕ) :
    GroupH (h.translation (Zp p)) (s+1) ≃ₗ[ℤ]
      (Fin (copies p (height p G) s) → ZMod p) := by
  let := zp_charZero p
  let := zp_pid p
  exact ((law_iso s (source h (Zp p))).restrictScalars ℤ).trans
    (LinearEquiv.piCongrRight fun _ => local_residue p)

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
