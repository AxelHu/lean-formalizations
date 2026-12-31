module
public import CommutingLifts.LieVerticesWeylCoordinates

/-!
# Sections parametrize the translation quotient without choosing a linear splitting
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
variable (s : Supported P X p) (B : Grid P X) (a : X)

theorem constant (r : NormGroup P) (hy : permute P X r B.slice = B.slice)
    (hv : slots P X r = 1) (i j : Index P X) :
    r.val (B.e (1,i)) = B.coord (r.val (B.e (1,j))) • B.e (1,i) := by
  have top : B.slice.val.val (B.e (1,i)) (B.e (1,j)) := by
    rw [slice_iff,point,point]
  have ha : (permute P X r B.slice).val.val (r.val (B.e (1,i))) (r.val (B.e (1,j))) := by
    change B.slice.val.val (r.val⁻¹ (r.val _)) (r.val⁻¹ (r.val _))
    exact (by rw [show r.val⁻¹ (r.val (B.e (1,i))) = B.e (1,i) from r.val.symm_apply_apply _,
      show r.val⁻¹ (r.val (B.e (1,j))) = B.e (1,j) from r.val.symm_apply_apply _]; exact top)
  rw [hy,slice_iff] at ha
  have hz : label P (r.val (B.e (1,i))) = i := by
    change label P (r.val • B.e (1,i)) = i
    rw [← on_label,hv,Perm.one_apply,B.position]
  exact (B.recover _).symm.trans (by rw [ha,hz,← B.step,mul_one])

include s a in
theorem identifies (r : Weyl P) (hy : onSections P r B.slice = B.slice)
    (hu : linear s r = 1) (hv : onSlots P r = 1) : r = 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective r
  change P.normalizerMonoidHom g = 1 at hu
  apply (QuotientGroup.eq_one_iff g).mpr
  apply Subgroup.mem_subgroupOf.mpr
  let c := B.coord (g.val (B.e (1,label P a)))
  have eq : g.val = c.val := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective x
    have h₁ : B.e (h,i) = h • B.e (1,i) := by rw [← B.step,mul_one]
    have h₂ : h • g.val (B.e (1,i)) = g.val (h • B.e (1,i)) := by
      have ht := conjugation g h (B.e (1,i))
      rw [hu] at ht
      exact ht
    rw [h₁,← h₂,B.constant g hy hv i (label P a)]
    change h • c • B.e (1,i) = c • h • B.e (1,i)
    rw [← mul_smul,← mul_smul,s.1 h c]
  exact eq.symm ▸ c.property

def triple (r : Weyl P) := (onSections P r B.slice,linear s r,onSlots P r)

include a in
theorem injective : Function.Injective (triple s B) := by
  intro g h e
  obtain ⟨ey,eu,ev⟩ : onSections P g B.slice = onSections P h B.slice ∧
      linear s g = linear s h ∧ onSlots P g = onSlots P h := by
    simpa only [triple,Prod.mk.injEq] using e
  apply inv_mul_eq_one.mp
  apply B.identifies s a
  · rw [map_mul,map_inv,Perm.mul_apply,← ey]
    exact (onSections P g).symm_apply_apply _
  · rw [map_mul,map_inv,eu,inv_mul_cancel]
  · rw [map_mul,map_inv,ev,inv_mul_cancel]

def coordinates (a : X) : Weyl P ≃ Sections P X × MulAut P × Perm (Index P X) :=
  Equiv.ofBijective (triple s B) ⟨B.injective s a,by
    rintro ⟨y,u,v⟩
    obtain ⟨g,hy,hu,hv⟩ := B.realizes s a y u v
    exact ⟨g,by rw [triple,hy,hu,hv]⟩⟩

end Grid
end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
