module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# Changing the coefficient ring after localising a lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable (p : ℕ) [Fact p.Prime] {A L B S : Type}
    [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L] [AddCommGroup B]
    [Module (Zp p) B] (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]

/-- The given local lattice is already the base change along the local integers. -/
theorem localized_base : IsBaseChange (Zp p) a :=
  (isLocalizedModule_iff_isBaseChange (primeIdeal p).primeCompl (Zp p) a).mp inferInstance

def extend (c : A →ₗ[ℤ] B) : L →ₗ[Zp p] B :=
  (localized_base p a).lift c

@[simp] theorem extend_apply (c : A →ₗ[ℤ] B) (x : A) : extend p a c (a x) = c x :=
  (localized_base p a).lift_eq c x

theorem extend_comp (c : A →ₗ[ℤ] B) : ((extend p a c).restrictScalars ℤ).comp a = c :=
  (localized_base p a).lift_comp c

variable [CommRing S] [Algebra (Zp p) S] [Module S B] [IsScalarTower (Zp p) S B]

theorem extend_base {c : A →ₗ[ℤ] B} (hc : IsBaseChange S c) :
    IsBaseChange S (extend p a c) := by
  apply (localized_base p a).of_comp
  rwa [extend_comp]

theorem extend_move {G : Type} [Group G] {ρ : Representation ℤ G A}
    {ρl : Representation (Zp p) G L} {ρS : Representation S G B} (c : A →ₗ[ℤ] B)
    (ha : ∀ g x, a (ρ g x) = ρl g (a x)) (hc : ∀ g x, c (ρ g x) = ρS g (c x))
    (g : G) (x : L) : extend p a c (ρl g x) = ρS g (extend p a c x) := by
  have h : (extend p a c).comp (ρl g) = ((ρS g).restrictScalars (Zp p)).comp (extend p a c) := by
    apply (localized_base p a).algHom_ext
    intro y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← ha,extend_apply,extend_apply]
    exact hc g y
  exact LinearMap.congr_fun h x

end
end CommutingLifts.LieVertices.NormChange
