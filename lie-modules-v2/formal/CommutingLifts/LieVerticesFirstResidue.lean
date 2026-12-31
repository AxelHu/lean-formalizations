module
public import CommutingLifts.LieVerticesFirstRational

/-!
# The actual residue representation with its given coefficients, before taking invariants.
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

open Cohomology

attribute [local instance] Residue.quotientModule

variable [Module (ZMod p) V]

def modMap (f : A →ₗ[ℤ] V) : Reduction (p : ℤ) A →ₗ[ZMod p] V :=
  let m : Reduction (p : ℤ) A →ₗ[ℤ] V :=
    (Adjacent.multiples (p : ℤ) (box ℤ A)).liftQ f (by
      rintro _ ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      change f ((p : ℤ) • (x : A)) = 0
      rw [map_smul,← Int.cast_smul_eq_zsmul (ZMod p),Int.cast_natCast,ZMod.natCast_self,zero_smul])
  m.toAddMonoidHom.toZModLinearMap p

omit [Free ℤ A] [Module.Finite ℤ A] in
theorem mod_at (x : A) : modMap (p := p) f (quotientMap (A := A) (p : ℤ) x) = f x := rfl

def residueIso (h : Extension (ZMod p) f) : Reduction (p : ℤ) A ≃ₗ[ZMod p] V := by
  let := MapLift.finite h
  let e := Residue.scalar p (Residue.free p (A := A))
  let := Module.Finite.equiv e.symm
  have sur : Function.Surjective (modMap (p := p) f) := by
    intro y
    obtain ⟨x,rfl⟩ := MapLift.surjective h y
    exact ⟨quotientMap (A := A) (p : ℤ) x,rfl⟩
  exact LinearEquiv.ofBijective (modMap (p := p) f)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (red_rank.trans h.size)).mpr sur,sur⟩

theorem fixed_mod {σ : Rep (ZMod p) G V} (h : Change ρ σ f) :
    finrank (ZMod p) (fixedSub (Residue.action p ρ)) = finrank (ZMod p) (fixedSub σ) := by
  have he : Equivariant (Residue.action p ρ) σ (residueIso h.toExtension).toLinearMap := by
    intro g x
    obtain ⟨y,rfl⟩ := quotient_onto (p : ℤ) x
    exact h.move g y
  exact ((fixedIso (Residue.action p ρ)).symm.trans
    ((groupIso _ he 0).trans (fixedIso σ))).finrank_eq

end LieLattice

end LieVertices

end
end CommutingLifts
