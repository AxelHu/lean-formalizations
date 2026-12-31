module
public import CommutingLifts.LieVerticesFirstSum

/-!
# First cohomology as a direct sum indexed by primes via actual field invariants.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith MapLift
namespace LieLattice

variable {p : ℕ} [Fact p.Prime] {G A V : Type} [Group G] [AddCommGroup A]
    [Free ℤ A] [Module.Finite ℤ A] [AddCommGroup V]
    {ρ : Rep ℤ G A} {f : A →ₗ[ℤ] V}

variable [Fintype G]

def first_all (ρ : Rep ℤ G A) (h : Squarefree (AddMonoid.exponent (GroupH ρ 1)))
    (r : ℕ → ℕ) (hr : ∀ (q : ℕ) [Fact q.Prime], Residue.difference q ρ = r q) :
    GroupH ρ 1 ≃ₗ[ℤ] SumAt r := by
  have hb (q : ℕ) (hq : Nat.Prime q) (hd : ¬q ∣ Fintype.card G) : r q = 0 := by
    let : Fact q.Prime := ⟨hq⟩
    exact (hr q).symm.trans (off_order hq h hd)
  let e (q : Primary.Index (Fintype.card G)) :
      (Fin (Residue.difference q.val ρ) → ZMod q.val) ≃ₗ[ℤ] (Fin (r q.val) → ZMod q.val) :=
    letI : Fact q.val.Prime := ⟨Primary.prime _ q⟩
    LinearEquiv.funCongrLeft ℤ (ZMod q.val) (finCongr (hr q.val).symm)
  exact ((first_of_squarefree ρ h).trans (LinearEquiv.piCongrRight e)).trans
    (to_primes Fintype.card_ne_zero r hb).symm

open Dynkin

variable {n : ℕ}

def first_subgroup (hn : 1 ≤ n) (H : Subgroup (Sn n))
    (h : Squarefree (AddMonoid.exponent (GroupH (Norms.sub (lieRep ℤ n) H) 1))) :
    GroupH (Norms.sub (lieRep ℤ n) H) 1 ≃ₗ[ℤ]
      SumAt (fun q => finrank (ZMod q) (fixedSub (Norms.sub (lieRep (ZMod q) n) H)) -
        finrank ℚ (fixedSub (Norms.sub (lieRep ℚ n) H))) :=
  first_all _ h _ fun q _ =>
    jump (comp _ (cast_change (ZMod q) hn) H.subtype) (comp _ (cast_change ℚ hn) H.subtype)

end LieLattice

end LieVertices

end
end CommutingLifts
