module

public import CommutingLifts.LieVerticesNormChangeField
public import CommutingLifts.LieVerticesNormChangeValues

/-!
# Compatibility with the canonical prime residue maps
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

section
variable (p : ℕ) [Fact p.Prime] {A L B S : Type}
    [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L] [AddCommGroup B]
    [Module (Zp p) B] (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
variable [Module (ZMod p) B]

/-- In prime coefficients the underlying integral map is the canonical
residue map, irrespective of the auxiliary local module structure. -/
theorem extend_residue (c : A →ₗ[ℤ] B) :
    (extend p a c).restrictScalars ℤ = MapInduce.residue (p := p) a c :=
  MapInduce.residue_unique (p := p) a c _ (extend_apply p a c)
end

variable (p : ℕ) [Fact p.Prime] {G T A L B : Type} [Group G] [Group T]
    [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L] [AddCommGroup B]
    [Algebra (Zp p) (ZMod p)] [Module (Zp p) B] [Module (ZMod p) B]
    [IsScalarTower (Zp p) (ZMod p) B]
    {ρ : Representation ℤ G A} {ρl : Representation (Zp p) G L} {ρS : Representation (ZMod p) G B}
    (φ : G →* T) (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (c : A →ₗ[ℤ] B) (ha : ∀ g x, a (ρ g x) = ρl g (a x))
    (hm : ∀ g x, c (ρ g x) = ρS g (c x))
variable [Fintype G] [Free ℤ A] [Module.Finite ℤ A]
    (h : invariants ρ φ ≤ normSpace ρ φ)

/-- Reducing the local invariants by the scalar transport gives the same
map as reducing the integral kernel invariants directly. -/
theorem toNorm_residue :
    let _ := local_fixed_localized p φ a ha h
    (toNorm p φ a c ha hm h).restrictScalars ℤ =
      MapInduce.residue (p := p) (fixedMap φ a ha) (normMap φ c hm h) := by
  let _ := local_fixed_localized p φ a ha h
  exact MapInduce.residue_unique (p := p) (fixedMap φ a ha) (normMap φ c hm h) _
    (toNorm_integral p φ a c ha hm h)

theorem toNorm_residue_apply (x : invariants ρl φ) :
    (toNorm p φ a c ha hm h x).val = MapInduce.residue (p := p) a c x.val :=
  LinearMap.congr_fun (extend_residue p a c) x.val

end
end CommutingLifts.LieVertices.NormChange
