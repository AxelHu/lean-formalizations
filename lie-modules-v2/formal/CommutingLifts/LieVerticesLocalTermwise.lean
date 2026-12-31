module
public import CommutingLifts.LieVerticesLocalPass
public import CommutingLifts.LieVerticesComplexIso

/-!
# Termwise Brauer quotient with its actual differential and action of the Weyl group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential FlagAction

namespace LocalBasis

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X]

local notation "M" => Matrix X X K
local notation "F" => fixedPoints P X


open Actual ChainPass
variable {ρ : G →* Matrix X X K} (hb : Based P ρ)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
variable {d : Matrix X X K} (hd : ∀ g : G, d * ρ g = ρ g * d) (sq : d*d = 0)

variable [Fintype G]

local notation "V" => Term.Quot P X K
local notation "τ" => Term.fixedIso (X := X) (K := K) hp

def delta (hb : Based P ρ) (hp : IsPGroup p P)
    (hd : ∀ g : G, d * ρ g = ρ g * d) : End K V :=
  Term.induce (T := P) (f := d) (fixed_cycle hb hd) hp

def residualRep (hb : Based P ρ) (hp : IsPGroup p P) : Representation K (Weyl P) V :=
  (Term.fixedIso (X := X) (K := K) hp).symm.conjRingEquiv.toMonoidHom.comp
    (Matrix.toLinAlgEquiv'.toMonoidHom.comp (weyl hb hp))

theorem delta_at (x : V) : τ (delta hb hp hd x) = lin (cut P d) (τ x) :=
  Term.conjugacy (T := P) (f := d) (fixed_cycle hb hd) hp x

theorem residual_at (g : Weyl P) (x : V) :
    τ (residualRep hb hp g x) = lin (weyl hb hp g) (τ x) := by
  change τ ((τ).symm (lin (weyl hb hp g) (τ x))) = _
  rw [LinearEquiv.apply_symm_apply]

theorem quotient_action (g : NormGroup P) :
    residualRep hb hp (toWeyl P g) = Term.induce (T := P) (f := ρ g.val) (moves hb g) hp := by
  apply LinearMap.ext
  intro x
  apply (τ).injective
  rw [residual_at]
  exact (Term.conjugacy (T := P) (f := ρ g.val) (moves hb g) hp x).symm

include sq in
theorem delta_square : delta hb hp hd * delta hb hp hd = 0 := by
  apply LinearMap.ext
  intro x
  apply (τ).injective
  rw [mul_apply_eq_comp,delta_at,delta_at,← mul_apply_eq_comp,
    lin_sq (cut_square hp (fixed_cycle hb hd) sq),LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

omit [Fintype G] [Fact p.Prime] [CharP K p] in
include hd in
theorem on_vectors (g : G) : Chain (lin d) (lin d) (lin (ρ g)) := by
  intro x
  change (Matrix.toLinAlgEquiv' d * Matrix.toLinAlgEquiv' (ρ g)) x =
    (Matrix.toLinAlgEquiv' (ρ g) * Matrix.toLinAlgEquiv' d) x
  rw [← map_mul,← map_mul,hd]

theorem delta_commutes (g : Weyl P) :
    Chain (delta hb hp hd) (delta hb hp hd) (residualRep hb hp g) := by
  intro x
  apply (τ).injective
  rw [delta_at,residual_at,residual_at,delta_at]
  exact on_vectors (commutes hb hp hd) g _

def termwise (hb : Based P ρ) (hp : IsPGroup p P) (hd : ∀ g : G, d * ρ g = ρ g * d) :=
  ChainPass.rep (ρ := residualRep hb hp) (d := delta hb hp hd) (delta_commutes hb hp hd)

def after (hb : Based P ρ) (hp : IsPGroup p P) (hd : ∀ g : G, d * ρ g = ρ g * d) :
    Homology (delta hb hp hd) ≃ₗ[K] Homology (lin (cut P d)) :=
  ChainPass.equiv (u := Term.fixedIso (X := X) (K := K) hp) (d := delta hb hp hd) (e := lin (cut P d))
    (fun x => (delta_at hb hp hd x).symm)

end LocalBasis

end LieVertices

end
end CommutingLifts
