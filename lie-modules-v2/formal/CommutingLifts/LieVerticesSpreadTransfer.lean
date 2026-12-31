module
public import CommutingLifts.LieVerticesSpreadCopies

/-!
# Restriction along an arbitrary homomorphism commutes with the two coefficient comparisons.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms NormChange IndFixed Deflation
namespace Spread

attribute [local instance] MapLift.tower
variable (p : ℕ) [Fact p.Prime] {G T J A L B S : Type} [Group G] [Group T] [Group J]
    [Fintype G] [Fintype J]
    [AddCommGroup A] [Free ℤ A] [Module.Finite ℤ A] [AddCommGroup L] [Module (Zp p) L]
    [AddCommGroup B] [CommRing S] [Nontrivial S] [Algebra (Zp p) S]
    [Module (Zp p) B] [Module S B] [IsScalarTower (Zp p) S B]
    {ρ : Representation ℤ G A} {ρl : Representation (Zp p) G L} {ρS : Representation S G B}
    (φ : G →* T) (hφ : Function.Surjective φ) (i : J →* T)
    (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (c : A →ₗ[ℤ] B) (ha : ∀ g x, a (ρ g x) = ρl g (a x))
    (hm : ∀ g x, c (ρ g x) = ρS g (c x)) (h : invariants ρ φ ≤ normSpace ρ φ)
    (hc : IsBaseChange S c)
    (d : SupportedCopies (R := Zp p) (A := ↥(invariants ρl φ)) (J := J)
      p ((deflate ρl φ hφ).comp i))

include ha hm h hc d

theorem norm_transport :
    SupportedCopies (R := S) (A := ↥(normSpace ρS φ)) (J := J)
      p ((normDeflate ρS φ hφ).comp i) :=
  transport (A := ↥(invariants ρl φ)) (B := ↥(normSpace ρS φ)) (R := S)
    (ρ := (deflate ρl φ hφ).comp i) (σ := (normDeflate ρS φ hφ).comp i)
    (toNorm_base p φ a c ha hm h hc)
    (fun g => toNorm_move p φ a c ha hm h hφ (i g)) d

theorem fixed_transport (hr : IsRegular (Fintype.card φ.ker : S)) :
    SupportedCopies (R := S) (A := ↥(invariants ρS φ)) (J := J)
      p ((deflate ρS φ hφ).comp i) :=
  transport (A := ↥(invariants ρl φ)) (B := ↥(invariants ρS φ)) (R := S)
    (ρ := (deflate ρl φ hφ).comp i) (σ := (deflate ρS φ hφ).comp i)
    (toFixed_base p φ a c ha hm h hc hr)
    (fun g => toFixed_move p φ a c ha hm hφ (i g)) d

end Spread

end LieVertices

end
end CommutingLifts
