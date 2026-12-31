module

public import CommutingLifts.LieVerticesNormChangeToFixed

/-!
# True norm images over arbitrary target coefficients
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
variable [Fintype G] [Free ℤ A] [Module.Finite ℤ A]
    (h : invariants ρ φ ≤ normSpace ρ φ)

/-- Base change from local invariants lands in the norm image, with no
restriction on the characteristic of the target. -/
def toNorm : invariants ρl φ →ₗ[Zp p] normSpace ρS φ :=
  normMap φ (extend p a c) (extend_move p a c ha hm) (local_covered p φ a ha h)

@[simp] theorem toNorm_apply (x : invariants ρl φ) :
    (toNorm p φ a c ha hm h x).val = extend p a c x.val := rfl

theorem toNorm_move (hφ : Function.Surjective φ) (t : T) (x : invariants ρl φ) :
    toNorm p φ a c ha hm h (deflate ρl φ hφ t x) =
      normDeflate ρS φ hφ t (toNorm p φ a c ha hm h x) :=
  normMap_move φ (extend p a c) (extend_move p a c ha hm) (local_covered p φ a ha h) hφ t x

@[simp] theorem toNorm_integral (x : invariants ρ φ) :
    toNorm p φ a c ha hm h (fixedMap φ a ha x) = normMap φ c hm h x :=
  Subtype.ext (extend_apply p a c x.val)

theorem toNorm_comp :
    ((toNorm p φ a c ha hm h).restrictScalars ℤ).comp (fixedMap φ a ha) =
      normMap φ c hm h := LinearMap.ext (toNorm_integral p φ a c ha hm h)

theorem toNorm_base (hc : IsBaseChange S c) :
    IsBaseChange S (toNorm p φ a c ha hm h) := by
  apply (local_fixed_base p φ a ha h).of_comp
  rw [toNorm_comp]
  exact normMap_base φ c hm h hc

theorem toNorm_inclusion (x : invariants ρl φ) :
    normInclusion ρS φ (toNorm p φ a c ha hm h x) = toFixed p φ a c ha hm x := rfl

end
end CommutingLifts.LieVertices.NormChange
