module
public import CommutingLifts.LieVerticesFirstResidue

/-!
# The primary exponent count is the fixed-space jump and vanishes away from the group order.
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

theorem jump {W : Type} [AddCommGroup W] [Module ℚ W] [Module (ZMod p) V]
    {q : A →ₗ[ℤ] W} {σ : Rep (ZMod p) G V} {τ : Rep ℚ G W}
    (hp : Change ρ σ f) (hq : Change ρ τ q) :
    Residue.difference p ρ = finrank (ZMod p) (fixedSub σ) - finrank ℚ (fixedSub τ) := by
  rw [Residue.difference,fixed_mod hp,fixed_rank hq]

variable [Fintype G]

theorem off_order (hp : p.Prime) (h : Squarefree (AddMonoid.exponent (GroupH ρ 1)))
    (hd : ¬p ∣ Fintype.card G) : Residue.difference p ρ = 0 := by
  have hz (x : KilledSub (p : ℤ) (GroupH ρ 1)) : x = 0 := by
    have he : IsCoprime (p : ℤ) (Fintype.card G : ℤ) :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
        (fun hd' => hd (Int.natCast_dvd_natCast.mp hd'))
    obtain ⟨a,b,hb⟩ := he
    have hx : (p : ℤ) • x.val = 0 := x.property
    have hg : (Fintype.card G : ℤ) • x.val = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact order_killed ρ 0 x.val
    apply Subtype.ext
    calc
      x.val = (a * (p : ℤ) + b * (Fintype.card G : ℤ)) • x.val := by rw [hb,one_smul]
      _ = 0 := by rw [add_smul,mul_smul,mul_smul,hx,hg,zsmul_zero,zsmul_zero,add_zero]
  let e := Residue.firstFactor p ρ hp h
  by_contra hh
  let i : Fin (Residue.difference p ρ) := ⟨0,Nat.pos_of_ne_zero hh⟩
  have h1 : (1 : Fin (Residue.difference p ρ) → ZMod p) = 0 := by
    rw [← e.apply_symm_apply 1,hz (e.symm 1),map_zero]
  exact one_ne_zero (congrFun h1 i : (1 : ZMod p) = 0)

end LieLattice

end LieVertices

end
end CommutingLifts
