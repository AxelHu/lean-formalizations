module
public import CommutingLifts.LieVerticesMatrix
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Retraction onto actual homology over a field
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Differential

open Module LinearMap

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def boundaries (d : End K V) : Submodule K (LinearMap.ker d) :=
  (LinearMap.range d).comap (LinearMap.ker d).subtype

abbrev Homology (d : End K V) := (LinearMap.ker d) ⧸ boundaries d

/-- A chain retraction onto the actual kernel modulo the image. -/
structure Retraction (d : End K V) where
  π : V →ₗ[K] Homology d
  ι : Homology d →ₗ[K] V
  h : End K V
  sq : d*d = 0
  closed : ∀ a, d (ι a) = 0
  descends : ∀ x : LinearMap.ker d, π x.val = (boundaries d).mkQ x
  retract : ∀ a, π (ι a) = a
  homotopy : ∀ x, ι (π x) + (d (h x) + h (d x)) = x

namespace Retraction

variable {d : End K V}

theorem kernel_mk (x : LinearMap.ker d) :
    (boundaries d).mkQ x = 0 ↔ x.val ∈ LinearMap.range d := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  rfl

theorem exists_retraction (hd : d*d = 0) : Nonempty (Retraction d) := by
  let B := LinearMap.range d
  let Z := LinearMap.ker d
  let q := (boundaries d).mkQ
  have hs (x : V) : d (d x) = 0 := LinearMap.congr_fun hd x
  obtain ⟨u, hu⟩ := LinearMap.exists_rightInverse_of_surjective d.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  have hu' (b : B) : d (u b) = b.val := congrArg Subtype.val (LinearMap.congr_fun hu b)
  obtain ⟨j, hj⟩ := LinearMap.exists_rightInverse_of_surjective q
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  have hj' (a : Homology d) : q (j a) = a := LinearMap.congr_fun hj a
  let r : V →ₗ[K] Z := (LinearMap.id - u.comp d.rangeRestrict).codRestrict Z (by
    intro x
    change d (x - u (d.rangeRestrict x)) = 0
    rw [map_sub, hu']
    exact sub_self _)
  have hr (x : Z) : r x.val = x := by
    apply Subtype.ext
    change x.val - u (d.rangeRestrict x.val) = x.val
    have hx : d.rangeRestrict x.val = 0 := Subtype.ext x.property
    rw [hx, map_zero, sub_zero]
  let b : V →ₗ[K] B := (Z.subtype.comp (r - j.comp (q.comp r))).codRestrict B (by
    intro x
    apply (kernel_mk (d := d) (r x - j (q (r x)))).mp
    change q (r x - j (q (r x))) = 0
    rw [map_sub, hj', sub_self])
  have hb (x : V) : b (d x) = d.rangeRestrict x := by
    let z : Z := ⟨d x, hs x⟩
    have hz : q z = 0 := (kernel_mk z).mpr ⟨x, rfl⟩
    apply Subtype.ext
    change (r z.val - j (q (r z.val))).val = z.val
    rw [hr z, hz, map_zero, sub_zero]
  refine ⟨⟨q.comp r, Z.subtype.comp j, u.comp b, hd, fun a => (j a).property, ?_, ?_, ?_⟩⟩
  · intro x
    exact congrArg q (hr x)
  · intro a
    change q (r (j a).val) = a
    rw [hr, hj']
  · intro x
    change (j (q (r x))).val + (d (u (b x)) + u (b (d x))) = x
    rw [hu', hb]
    change (j (q (r x))).val + ((x - u (d.rangeRestrict x) - (j (q (r x))).val) +
      u (d.rangeRestrict x)) = x
    abel

theorem kills (s : Retraction d) (x : V) : s.π (d x) = 0 := by
  let z : LinearMap.ker d := ⟨d x, LinearMap.congr_fun s.sq x⟩
  exact (s.descends z).trans ((kernel_mk z).mpr ⟨x, rfl⟩)

end Retraction
end Differential

end LieVertices

end
end CommutingLifts
