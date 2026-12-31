module
public import CommutingLifts.LieVerticesTwoTate

/-!
# An equivariant algebra comparison from coordinates on fixed vectors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

namespace Involution

open Differential Module

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    {P : Subgroup G} {z : G}

variable {Y : Type} [AddCommGroup Y] [Module K Y]
variable (q : LinearMap.ker (delta K V z) →ₗ[K] Y)

def identify (hk : boundaries (delta K V z) = q.ker) (hs : Function.Surjective q) :
    Tate K V z ≃ₗ[K] Y :=
  (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hs)

variable [CharP K 2] [Fintype G] (h : TwoTrace.Pair P z)
    (hk : boundaries (delta K V z) = q.ker) (hs : Function.Surjective q)

def transport (h : TwoTrace.Pair P z) (hk : boundaries (delta K V z) = q.ker)
    (hs : Function.Surjective q) :
    Brauer P (End K V) ≃+* End K Y :=
  (compare h).trans (identify q hk hs).conjRingEquiv

theorem transport_on (f : invariantRing P (End K V)) (x : LinearMap.ker (delta K V z)) :
    transport q h hk hs (br P f) (q x) = q ⟨f.val x.val,preserved h f x.property⟩ := by
  let l := identify q hk hs
  change l (compare h (br P f) (l.symm (l ((boundaries _).mkQ x)))) = _
  rw [l.symm_apply_apply, compare_on]
  rfl

variable [Module (MonoidAlgebra K (Weyl P)) Y]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]

theorem natural (he : ∀ (g : NormGroup P) (x : LinearMap.ker (delta K V z)),
    q ⟨act K G V g.val x.val, translated h g x⟩ = act K (Weyl P) Y (toWeyl P g) (q x))
    (g : NormGroup P) (u : Brauer P (End K V)) :
    transport q h hk hs (normalAct g u) = toWeyl P g • transport q h hk hs u := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  change transport q h hk hs (br P (conjugate g f)) = toWeyl P g • transport q h hk hs (br P f)
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hs y
  rw [transport_on, conjugate_apply]
  have hgi := he g⁻¹ x
  rw [map_inv] at hgi
  change _ = act K (Weyl P) Y (toWeyl P g)
    (transport q h hk hs (br P f) (act K (Weyl P) Y (toWeyl P g)⁻¹ (q x)))
  rw [← hgi, transport_on, ← he]
  rfl

end Involution

end Actual

end LieVertices

end
end CommutingLifts
