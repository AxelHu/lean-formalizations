module
public import CommutingLifts.LieVerticesGrid

/-!
# Lifting automorphisms and orbit permutations between arbitrary sections
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition
open scoped Symmetry
namespace Normal
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

namespace Grid
variable (B C : Grid P X) (u : MulAut P) (v : Perm (Index P X))

def exchange : Perm X :=
  B.e.symm.trans ((u.toEquiv.prodCongr v).trans C.e)

theorem apply_exchange (h : P) (i : Index P X) :
    B.exchange C u v (B.e (h,i)) = C.e (u h,v i) := by
  simp only [exchange,Equiv.trans_apply,B.e.symm_apply_apply]
  rfl

theorem conjugate (h : P) :
    B.exchange C u v * h.val * (B.exchange C u v)⁻¹ = (u h).val := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Equiv.ext
  intro x
  obtain ⟨⟨g,i⟩,rfl⟩ := B.e.surjective x
  change B.exchange C u v (h • B.e (g,i)) = (u h) • B.exchange C u v (B.e (g,i))
  rw [← B.step,apply_exchange,map_mul,C.step,apply_exchange]

def lift : NormGroup P := by
  refine ⟨B.exchange C u v,Subgroup.mem_normalizer_iff.mpr ?_⟩
  intro x
  constructor
  · intro hx
    rw [B.conjugate C u v ⟨x,hx⟩]
    exact (u _).property
  · intro hx
    obtain ⟨h,he⟩ := u.surjective ⟨_,hx⟩
    have eq := B.conjugate C u v h
    rw [he] at eq
    have hx' : h.val = x := mul_left_cancel (mul_right_cancel eq)
    exact hx' ▸ h.property

theorem at_lift (h : P) (i : Index P X) :
    (B.lift C u v).val (B.e (h,i)) = C.e (u h,v i) :=
  B.apply_exchange C u v h i

theorem linear_lift : P.normalizerMonoidHom (B.lift C u v) = u :=
  MulEquiv.ext fun h => Subtype.ext (B.conjugate C u v h)

theorem slots_lift : slots P X (B.lift C u v) = v := by
  apply Equiv.ext
  intro i
  let t := B.e (1,i)
  have h := on_label (B.lift C u v) t
  change slots P X (B.lift C u v) (label P (B.e (1,i))) =
    label P ((B.lift C u v).val (B.e (1,i))) at h
  rwa [at_lift,C.position,B.position] at h

theorem slices : permute P X (B.lift C u v) B.slice = C.slice := by
  apply Subtype.ext
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  let g := (B.lift C u v).val
  obtain ⟨a,rfl⟩ := g.surjective x
  obtain ⟨b,rfl⟩ := g.surjective y
  change B.coord (g⁻¹ (g a)) = B.coord (g⁻¹ (g b)) ↔ C.coord (g a) = C.coord (g b)
  rw [show g⁻¹ (g a) = a from g.symm_apply_apply a,
    show g⁻¹ (g b) = b from g.symm_apply_apply b]
  obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective a
  obtain ⟨⟨k,j⟩,rfl⟩ := B.e.surjective b
  unfold g
  rw [at_lift,at_lift,B.point,B.point,C.point,C.point,u.injective.eq_iff]

def includeSlots : Perm (Index P X) →* NormGroup P where
  toFun := B.lift B 1
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective x
    exact B.at_lift B 1 1 h i
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective x
    rw [Subgroup.coe_mul,Perm.mul_apply,at_lift,at_lift,at_lift]
    rfl

end Grid
end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
