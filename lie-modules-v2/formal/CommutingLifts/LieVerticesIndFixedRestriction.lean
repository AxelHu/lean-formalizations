module

public import CommutingLifts.LieVerticesIndFixedCosets

/-!
# The natural inclusion and the intersection of kernels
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

/-- Vectors fixed under the intersection of the subgroup with the kernel. -/
abbrev small := invariants (Norms.sub ρ S) (φ.comp S.subtype)

def ins : invariants ρ φ →ₗ[R] small ρ φ S where
  toFun x := ⟨x.val, fun k => x.property (⟨k.val.val,k.property⟩ : φ.ker)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ins_apply (x : invariants ρ φ) : (ins ρ φ S x).val = x.val := rfl

theorem ins_move (t : T) (x : invariants ρ φ) :
    ins ρ φ S (deflate ρ φ hφ t x) =
      deflate (Norms.sub ρ S) (φ.comp S.subtype) hs t (ins ρ φ S x) := by
  obtain ⟨s,rfl⟩ := hs t
  apply Subtype.ext
  rw [ins_apply,deflate_move]
  exact deflate_move ρ φ hφ s.val x

/-- Equal quotient images and equal cosets suffice for equal values. -/
theorem small_congr (x : small ρ φ S) {u v : G}
    (hq : (u : G ⧸ S) = (v : G ⧸ S)) (hp : φ u = φ v) :
    ρ u x.val = ρ v x.val := by
  let s : S := ⟨v⁻¹*u,QuotientGroup.eq.mp hq.symm⟩
  let k : (φ.comp S.subtype).ker := ⟨s,by
    change φ (v⁻¹*u) = 1
    rw [map_mul,map_inv,hp,inv_mul_cancel]⟩
  have hx : ρ (v⁻¹*u) x.val = x.val := x.property k
  calc
    _ = ρ (v*(v⁻¹*u)) x.val := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul,mul_apply_eq_comp,hx]

end
end CommutingLifts.LieVertices.IndFixed
