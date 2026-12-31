module
public import CommutingLifts.LieVerticesNormalFlags

/-!
# Free orbits and the transversals of the orbit partition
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
variable {G X : Type} [Group G] [MulAction G X] {P : Subgroup G} {p : ℕ}

/-- One equivariant labelling of the free orbits, with the unaltered orbit set. -/
structure Grid (P : Subgroup G) (X : Type) [MulAction G X] where
  e : (P × Index P X) ≃ X
  position : ∀ g i, label P (e (g,i)) = i
  step : ∀ h g i, e (h*g,i) = h • e (g,i)

namespace Grid

variable (B : Grid P X) (s : Supported P X p)

def coord (x : X) := (B.e.symm x).1

@[simp] theorem point (g : P) (i : Index P X) : B.coord (B.e (g,i)) = g := by
  rw [coord,B.e.symm_apply_apply]

@[simp] theorem recover (x : X) : B.e (B.coord x,label P x) = x := by
  obtain ⟨⟨g,i⟩,rfl⟩ := B.e.surjective x
  rw [point,B.position]

theorem offset (h : P) (x : X) : B.coord (h • x) = h * B.coord x := by
  obtain ⟨⟨g,i⟩,rfl⟩ := B.e.surjective x
  rw [← B.step,point,point]

def level : Inv P X := pack (Setoid.ker B.coord) (by
  intro g i j h
  change B.coord (g • i) = B.coord (g • j)
  rw [offset,offset,show B.coord i = B.coord j from h])

def slice : Sections P X := by
  refine ⟨B.level,?_,?_⟩
  · rw [joined]
    apply Subtype.ext
    apply Setoid.eq_top_iff.mpr
    intro x y
    refine ⟨B.coord y * (B.coord x)⁻¹,?_⟩
    change B.coord (_ • x) = B.coord y
    rw [offset,inv_mul_cancel_right]
  · apply le_antisymm _ bot_le
    intro x y h
    have t : label P x = label P y := (label_iff x y).mpr h.2
    change x = y
    exact (B.recover x).symm.trans (by rw [t, show B.coord x = B.coord y from h.1,B.recover])

theorem slice_iff (x y : X) : B.slice.val.val x y ↔ B.coord x = B.coord y := Iff.rfl

include s in
theorem free {h g : P} {x : X} (e : h • x = g • x) : h = g := by
  have ht := s.2.2 (g⁻¹*h) x (by rw [mul_smul,e,inv_smul_smul])
  exact (inv_mul_eq_one.mp ht).symm

def ofChoice (s : Supported P X p) (f : Index P X → X)
    (hf : ∀ i, label P (f i) = i) : Grid P X where
  e := Equiv.ofBijective (fun z : P × Index P X => z.1 • f z.2) (by
    constructor
    · rintro ⟨h,i⟩ ⟨g,j⟩ e
      change h • f i = g • f j at e
      have eq := congrArg (label P) e
      rw [label_move,label_move,hf,hf] at eq
      subst j
      exact Prod.ext (free s e) rfl
    · intro x
      obtain ⟨g,hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
        ((label_iff x (f (label P x))).mp (hf _).symm))
      exact ⟨⟨g,label P x⟩,hg⟩)
  position g i := (label_move g _).trans (hf i)
  step h g i := mul_smul h g (f i)

include s in
theorem exists_grid : Nonempty (Grid P X) := by
  choose f hf using (show Function.Surjective (label P (X := X)) from Quotient.mk_surjective)
  exact ⟨ofChoice s f hf⟩

include s in
theorem represents (a : X) (y : Sections P X) : ∃ C : Grid P X, C.slice = y := by
  have aux : ∀ i : Index P X, ∃ x, label P x = i ∧ y.val.val a x := by
    intro i
    induction i using Quotient.inductionOn with | _ x =>
    obtain ⟨g,hg⟩ := transitive y a x
    exact ⟨g⁻¹ • x,label_move _ _,by simpa using move y.val g⁻¹ hg⟩
  choose f hf he using aux
  let C := ofChoice s f hf
  refine ⟨C,transverse_anti C.slice y ?_⟩
  intro x z
  obtain ⟨⟨h,i⟩,rfl⟩ := C.e.surjective x
  obtain ⟨⟨g,j⟩,rfl⟩ := C.e.surjective z
  rw [C.slice_iff,C.point,C.point]
  rintro rfl
  exact move y.val h (y.val.val.trans (y.val.val.symm (he i)) (he j))

end Grid
end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
