module

public import CommutingLifts.LieVerticesIndFixedRestriction

/-!
# Equivariance of individual relative trace terms
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T A : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T) (hφ : Function.Surjective φ)
    (S : Subgroup G) (hs : Function.Surjective (φ.comp S.subtype))

def term (q : G ⧸ S) : small ρ φ S →ₗ[R] A :=
  (ρ (kernelRep φ S hs q).val).comp (small ρ φ S).subtype

/-- Each term is independent of the choice of kernel representative. -/
@[simp] theorem term_mk (k : φ.ker) (x : small ρ φ S) :
    term ρ φ S hs (k.val : G ⧸ S) x = ρ k.val x.val := by
  apply small_congr ρ φ S x (kernelRep_mk φ S hs _)
  rw [MonoidHom.mem_ker.mp (kernelRep φ S hs _).property,MonoidHom.mem_ker.mp k.property]

/-- After lifting the acting element in the subgroup, the translated summand
lies over the left translate of its coset. No section homomorphism is used. -/
theorem term_move (g : G) (q : G ⧸ S) (x : small ρ φ S) :
    term ρ φ S hs (g • q) (deflate (Norms.sub ρ S) (φ.comp S.subtype) hs (φ g) x) =
      ρ g (term ρ φ S hs q x) := by
  let s := lift (φ.comp S.subtype) hs (φ g)
  have h : φ s.val = φ g := lift_eq (φ.comp S.subtype) hs _
  let u := kernelRep φ S hs (g • q)
  let v := kernelRep φ S hs q
  change ρ u.val (ρ s.val x.val) = ρ g (ρ v.val x.val)
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
  apply small_congr
  · calc
      _ = (u.val : G ⧸ S) := QuotientGroup.mk_mul_of_mem u.val s.property
      _ = g • q := kernelRep_mk φ S hs _
      _ = _ := congrArg (g • ·) (kernelRep_mk φ S hs q).symm
  · rw [map_mul, map_mul, MonoidHom.mem_ker.mp u.property,
      MonoidHom.mem_ker.mp v.property, one_mul, mul_one, h]

end
end CommutingLifts.LieVertices.IndFixed
