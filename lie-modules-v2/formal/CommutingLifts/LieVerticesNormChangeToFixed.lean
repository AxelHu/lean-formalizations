module

public import CommutingLifts.LieVerticesNormChangeLocal

/-!
# Actual invariant modules over coefficients with regular kernel order
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable (p : ℕ) [Fact p.Prime] {G T A L B S : Type} [Group G] [Group T]
    [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L] [AddCommGroup B]
    [CommRing S] [Algebra (Zp p) S] [Module (Zp p) B] [Module S B] [IsScalarTower (Zp p) S B]
    {ρ : Representation ℤ G A} {ρl : Representation (Zp p) G L} {ρS : Representation S G B}
    (φ : G →* T) (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (c : A →ₗ[ℤ] B) (ha : ∀ g x, a (ρ g x) = ρl g (a x))
    (hm : ∀ g x, c (ρ g x) = ρS g (c x))

def toFixed : invariants ρl φ →ₗ[Zp p] invariants ρS φ :=
  fixedMap φ (extend p a c) (extend_move p a c ha hm)

@[simp] theorem toFixed_apply (x : invariants ρl φ) :
    (toFixed p φ a c ha hm x).val = extend p a c x.val := rfl

theorem toFixed_move (hφ : Function.Surjective φ) (t : T) (x : invariants ρl φ) :
    toFixed p φ a c ha hm (deflate ρl φ hφ t x) =
      deflate ρS φ hφ t (toFixed p φ a c ha hm x) :=
  fixedMap_move φ (extend p a c) (extend_move p a c ha hm) hφ t x

@[simp] theorem toFixed_integral (x : invariants ρ φ) :
    toFixed p φ a c ha hm (fixedMap φ a ha x) = fixedMap φ c hm x :=
  Subtype.ext (extend_apply p a c x.val)

theorem toFixed_comp :
    ((toFixed p φ a c ha hm).restrictScalars ℤ).comp (fixedMap φ a ha) = fixedMap φ c hm :=
  LinearMap.ext (toFixed_integral p φ a c ha hm)

variable [Fintype G] [Free ℤ A] [Module.Finite ℤ A]
    (h : invariants ρ φ ≤ normSpace ρ φ)

include h in
/-- In particular this applies over ramified coefficient domains
of characteristic zero. The order need not be invertible. -/
theorem toFixed_base (hc : IsBaseChange S c) (hr : IsRegular (Fintype.card φ.ker : S)) :
    IsBaseChange S (toFixed p φ a c ha hm) := by
  apply (local_fixed_base p φ a ha h).of_comp
  rw [toFixed_comp]
  exact fixedMap_base φ c hm h hc hr

end
end CommutingLifts.LieVertices.NormChange
