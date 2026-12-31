module

public import CommutingLifts.LieVerticesHigherListedRestriction

/-!
# The coordinate form of a system of imprimitivity
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {X : Type} [MulAction G X]

open MulAction Norms

/-- A coordinate changes along an orbit, and on its stabilizer the
specified representation gives the change in that coordinate. -/
structure Fibres (ρ : Rep R G M) (σ : (x : X) → Rep R (stabilizer G x) A) where
  e : M ≃ₗ[R] (X → A)
  depends : ∀ g x v w, e v x = e w x → e (ρ g v) (g • x) = e (ρ g w) (g • x)
  stable : ∀ x (h : stabilizer G x) v, e (ρ h.val v) x = σ x h (e v x)

abbrev Orbits (G X : Type) [Group G] [MulAction G X] := Quotient (orbitRel G X)

namespace Fibres

variable {ρ : Rep R G M} {σ : (x : X) → Rep R (stabilizer G x) A}
    (S : Fibres ρ σ)

def record (v : M) (i : Orbits G X) : induced (σ i.out) :=
  ⟨fun g => S.e (ρ g v) i.out,fun h g => by
    dsimp only
    rw [map_mul,mul_apply_eq_comp,S.stable]⟩

def assemble : M →ₗ[R] ((i : Orbits G X) → induced (σ i.out)) where
  toFun := S.record
  map_add' v w := funext fun i => Subtype.ext (funext fun g => by
    change S.e (ρ g (v+w)) i.out = S.e (ρ g v) i.out + S.e (ρ g w) i.out
    rw [map_add,map_add,Pi.add_apply])
  map_smul' r v := funext fun i => Subtype.ext (funext fun g => by
    change S.e (ρ g (r • v)) i.out = r • S.e (ρ g v) i.out
    rw [map_smul,map_smul,Pi.smul_apply])

omit [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] in
theorem reach (G : Type) [Group G] [MulAction G X] (x : X) :
    ∃ (i : Orbits G X) (w : G), w • x = i.out := by
  let i : Orbits G X := Quotient.mk (orbitRel G X) x
  exact ⟨i,mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.eq.mp i.out_eq))⟩

theorem injective : Function.Injective S.assemble := by
  intro y z h
  apply S.e.injective
  funext x
  obtain ⟨i,w,hw⟩ := reach G x
  have he : S.e (ρ w y) i.out = S.e (ρ w z) i.out :=
    congrFun (congrArg Subtype.val (congrFun h i)) w
  have k := S.depends w⁻¹ i.out _ _ he
  rwa [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
    one_apply_eq_self,one_apply_eq_self,← hw,inv_smul_smul] at k

end Fibres

end
end CommutingLifts.LieVertices.Higher
