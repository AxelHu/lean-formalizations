module
public import CommutingLifts.LieVerticesSpreadIntegral

/-!
# Interpolate two compatible presentations over the integers through arbitrary intermediate scalars.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Spread

variable {Z G U V W R S : Type} [Group G] [CommRing R] [CommRing S] [Algebra R S]
    [CommRing Z] [Algebra Z R] [Algebra Z S] [IsScalarTower Z R S]
    [AddCommGroup U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module S W] [IsScalarTower R S W] [Module Z U] [Module Z V] [Module Z W]
    [IsScalarTower Z R V] [IsScalarTower Z R W] [IsScalarTower Z S W] {ρ : Representation Z G U}
    {σ : Representation R G V} {τ : Representation S G W}
    {a : U →ₗ[Z] V} (ha : IsBaseChange R a) (c : U →ₗ[Z] W) (hc : IsBaseChange S c)
    (ma : ∀ g x, a (ρ g x) = σ g (a x)) (mc : ∀ g x, c (ρ g x) = τ g (c x))

include hc in
theorem through_base : IsBaseChange S (ha.lift c) := by
  apply ha.of_comp
  rw [ha.lift_comp]
  exact hc

omit [Algebra Z S] [IsScalarTower Z R S] [IsScalarTower Z S W] in
include ma mc in
theorem through_move (g : G) (x : V) :
    ha.lift c (σ g x) = τ g (ha.lift c x) := by
  have h : (ha.lift c).comp (σ g) = ((τ g).restrictScalars R).comp (ha.lift c) := by
    apply ha.algHom_ext
    intro y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← ma,ha.lift_eq,ha.lift_eq]
    exact mc g y
  exact LinearMap.congr_fun h x

include ha ma mc hc in
theorem through_exists : ∃ f : V →ₗ[R] W, IsBaseChange S f ∧
    (∀ g x, f (σ g x) = τ g (f x)) ∧ ∀ x, f (a x) = c x :=
  ⟨ha.lift c,through_base (ha := ha) (c := c) hc,
    through_move (ha := ha) (c := c) ma mc,ha.lift_eq c⟩

end Spread

end LieVertices

end
end CommutingLifts
