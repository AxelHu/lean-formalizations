module
public import CommutingLifts.LieVerticesSplit

/-!
# A pair of additive generalized inverses yields an explicit splitting of the endomorphism complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Differential

variable {R A : Type} [Ring R] [Ring A] {d : R}

def comm (d : R) : R →+ R := AddMonoidHom.mulLeft d - AddMonoidHom.mulRight d
def border (d : R) : R →+ R := AddMonoidHom.mulLeft d + AddMonoidHom.mulRight d

theorem comm_eq (d x : R) : comm d x = d*x - x*d := rfl
theorem border_eq (d x : R) : border d x = d*x + x*d := rfl

structure Inverses (d : R) where
  sq : d*d = 0
  upper : R →+ R
  lower : R →+ R
  hu : ∀ x, border d (upper (border d x)) = border d x
  hl : ∀ x, comm d (lower (comm d x)) = comm d x

namespace Inverses

variable (r : Inverses d) (E : Homotopy d ≃+* A)

def clean : R →+ cycles d where
  toFun x := ⟨x - r.lower (comm d x), sub_eq_zero.mp (show
    comm d (x - r.lower (comm d x)) = 0 by rw [map_sub,r.hl,sub_self])⟩
  map_zero' := Subtype.ext (show (0 : R)-r.lower (comm d 0) = 0 by
    rw [map_zero,map_zero,sub_zero])
  map_add' x y := Subtype.ext (show (x+y)-r.lower (comm d (x+y)) =
    x-r.lower (comm d x)+(y-r.lower (comm d y)) by rw [map_add,map_add]; abel)

theorem clean_on (x : cycles d) : r.clean x.val = x := by
  apply Subtype.ext
  change x.val - r.lower (comm d x.val) = x.val
  rw [comm_eq,cycle,sub_self,map_zero,sub_zero]

def correct : R →+ R := AddMonoidHom.id R - (border d).comp r.upper

theorem correct_eq (x : R) : r.correct x = x - border d (r.upper x) := rfl

def name : cycles d →+* A := E.toRingHom.comp (Ideal.Quotient.mk (nulls d))

theorem name_onto : Function.Surjective (name E) :=
  E.surjective.comp Ideal.Quotient.mk_surjective

theorem name_vanish (x : cycles d) : name E x = 0 ↔ x ∈ nulls d := by
  change E (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff E E.injective,Ideal.Quotient.eq_zero_iff_mem]

theorem unique {x y : cycles d} (he : name E x = name E y) :
    r.correct x.val = r.correct y.val := by
  have h := (name_vanish E (x-y)).mp (by rw [map_sub,he,sub_self])
  obtain ⟨z,hz⟩ := h
  change border d z = x.val-y.val at hz
  rw [← sub_eq_zero,← map_sub,← hz,correct_eq,r.hu,sub_self]

def chooseRep (a : A) := (name_onto E a).choose

theorem choose_eq (a : A) : name E (chooseRep E a) = a := (name_onto E a).choose_spec

def sectionOf : A →+ R where
  toFun a := r.correct (chooseRep E a).val
  map_zero' := by
    have h := r.unique E (x := chooseRep E 0) (y := 0) ((choose_eq E 0).trans (map_zero _).symm)
    exact h.trans (map_zero r.correct)
  map_add' a b := by
    have h := r.unique E (x := chooseRep E (a+b)) (y := chooseRep E a + chooseRep E b)
      (by rw [choose_eq,map_add,choose_eq,choose_eq])
    exact h.trans (map_add r.correct _ _)

theorem section_name (x : cycles d) : r.sectionOf E (name E x) = r.correct x.val :=
  r.unique E (choose_eq E _)

def exactOf (r : Inverses d) (x : R) : cycles d := ⟨border d x,by
  change d * (d*x + x*d) = (d*x + x*d) * d
  rw [mul_add,add_mul,← mul_assoc d d,mul_assoc x d d,r.sq,zero_mul,mul_zero,
    zero_add,add_zero,mul_assoc]⟩

theorem name_exact (x : R) : name E (r.exactOf x) = 0 := (name_vanish E _).mpr ⟨x,rfl⟩

def proj : R →+ A := (name E).toAddMonoidHom.comp r.clean

theorem proj_on (x : cycles d) : r.proj E x.val = name E x := congrArg (name E) (r.clean_on x)

theorem section_on (x : cycles d) :
    r.sectionOf E (name E x) = (x-r.exactOf (r.upper x.val)).val :=
  r.section_name E x

def splitting : Split d A where
  sq := r.sq
  proj := r.proj E
  sectionMap := r.sectionOf E
  up := r.upper.comp ((cycles d).subtype.toAddMonoidHom.comp r.clean)
  down := r.lower
  retract := by
    intro a
    obtain ⟨x,rfl⟩ := name_onto E a
    rw [r.section_on,r.proj_on,map_sub,r.name_exact,sub_zero]
  closed := by
    intro a
    obtain ⟨x,rfl⟩ := name_onto E a
    rw [r.section_on,cycle]
  exacts := fun x => (r.proj_on E (r.exactOf x)).trans (r.name_exact E x)
  homotopy := by
    intro x
    change r.sectionOf E (name E (r.clean x)) + border d (r.upper (r.clean x).val) +
      r.lower (comm d x) = x
    rw [r.section_name,r.correct_eq,sub_add_cancel]
    exact sub_add_cancel x _
  unit := (r.proj_on E 1).trans (map_one _)
  mult x y hx hy := by
    let a : cycles d := ⟨x,hx⟩
    let b : cycles d := ⟨y,hy⟩
    exact (r.proj_on E (a*b)).trans ((map_mul (name E) a b).trans
      (congrArg₂ (· * ·) (r.proj_on E a).symm (r.proj_on E b).symm))

end Inverses
end Differential

end LieVertices

end
end CommutingLifts
