module
public import CommutingLifts.LieVerticesSpreadTransfer

/-!
# Each prescribed multiplicity survives on the image of the kernel norm.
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
variable (p : ℕ) [Fact p.Prime] {G T A L B S : Type} [Group G] [Group T] [Fintype G] [Fintype T]
    [AddCommGroup A] [Free ℤ A] [Module.Finite ℤ A] [AddCommGroup L] [Module (Zp p) L]
    [AddCommGroup B] [CommRing S] [Nontrivial S] [Algebra (Zp p) S]
    [Module (Zp p) B] [Module S B] [IsScalarTower (Zp p) S B]
    {ρ : Representation ℤ G A} {ρl : Representation (Zp p) G L} {ρS : Representation S G B}
    (φ : G →* T) (hφ : Function.Surjective φ)
    (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (c : A →ₗ[ℤ] B) (ha : ∀ g x, a (ρ g x) = ρl g (a x))
    (hm : ∀ g x, c (ρ g x) = ρS g (c x)) (h : invariants ρ φ ≤ normSpace ρ φ)
    (hc : IsBaseChange S c)
    {I : Type} [Fintype I] {Q : I → Subgroup T} (e : ∀ i, Source.Elementary (Q i) p)
    {m : I → ℕ} (D : LieLattice.copies e (Zp p) (deflate ρl φ hφ) m)

include ha hm h hc D

theorem norm_count :
    Nonempty (LieLattice.copies e S (normDeflate ρS φ hφ) m) :=
  ⟨carry (A := ↥(invariants ρl φ)) (B := ↥(normSpace ρS φ)) (R := S)
    (ρ := deflate ρl φ hφ) (σ := normDeflate ρS φ hφ) e
    (toNorm_base p φ a c ha hm h hc)
    (toNorm_move p φ a c ha hm h hφ) D⟩

end Spread

end LieVertices

end
end CommutingLifts
