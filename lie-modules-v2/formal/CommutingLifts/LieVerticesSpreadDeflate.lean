module
public import CommutingLifts.LieVerticesSpreadThrough

/-!
# Change invariants from one coefficient domain to another using a common integral model.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms NormChange IndFixed
namespace Spread

variable {G T U V W R S : Type} [Group G] [Group T] [Fintype G]
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup U] [Free ℤ U] [Module.Finite ℤ U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module S W] [IsScalarTower R S W]
    {ρ : Representation ℤ G U} {σ : Representation R G V} {τ : Representation S G W}
    (φ : G →* T) (hφ : Function.Surjective φ)
    (a : U →ₗ[ℤ] V) (ha : IsBaseChange R a) (c : U →ₗ[ℤ] W) (hc : IsBaseChange S c)
    (ma : ∀ g x, a (ρ g x) = σ g (a x)) (mc : ∀ g x, c (ρ g x) = τ g (c x))
    (h : invariants ρ φ ≤ normSpace ρ φ)
    (hr : IsRegular (Fintype.card φ.ker : R)) (hs : IsRegular (Fintype.card φ.ker : S))

include ha hc h hr hs in
theorem compare_deflation :
    ∃ f : invariants σ φ →ₗ[R] invariants τ φ, IsBaseChange S f ∧
      (∀ g x, f (deflate σ φ hφ g x) = deflate τ φ hφ g (f x)) ∧
      (∀ x, f (fixedMap φ a ma x) = fixedMap φ c mc x) :=
  through_exists (Z := ℤ) (R := R) (S := S) (U := ↥(invariants ρ φ)) (V := ↥(invariants σ φ))
    (W := ↥(invariants τ φ)) (ρ := deflate ρ φ hφ) (σ := deflate σ φ hφ)
    (τ := deflate τ φ hφ) (a := fixedMap φ a ma)
    (ha := fixedMap_base φ a ma h ha hr) (c := fixedMap φ c mc)
    (hc := fixedMap_base φ c mc h hc hs)
    (ma := fixedMap_move φ a ma hφ) (mc := fixedMap_move φ c mc hφ)

end Spread

end LieVertices

end
end CommutingLifts
