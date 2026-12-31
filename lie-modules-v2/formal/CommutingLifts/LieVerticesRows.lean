module
public import CommutingLifts.LieVerticesScalarPair

/-!
# Splitting a sum of comparison maps and the unused target rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cohomology

variable {R : Type} [CommRing R] {A B : Window R}

namespace Arrow

variable (f : Arrow A B) (I : Type) [Fintype I] (D : Window R)

/-- Separate one distinguished coordinate from the other copies. -/
abbrev copies (W : Window R) := W.prod (Window.family (fun _ : I => W))

def total (X : Space R) : (X × (I → X)) →ₗ[R] X where
  toFun x := x.1 + ∑ i, x.2 i
  map_add' x y := by
    change x.1 + y.1 + ∑ i, (x.2 i + y.2 i) = (x.1 + ∑ i, x.2 i) + (y.1 + ∑ i, y.2 i)
    rw [sum_add_distrib]
    abel
  map_smul' r x := by
    change r • x.1 + ∑ i, r • x.2 i = r • (x.1 + ∑ i, x.2 i)
    rw [smul_add, smul_sum]

theorem total_comm (a : A.left) (w : I → A.left) :
    f.m (A.u a + ∑ i, A.u (w i)) = B.d (f.l (a + ∑ i, w i)) := by
  rw [← map_sum, ← map_add, f.comm]

/-- Sum the copies into the first row, landing at zero in all other rows. -/
def row : Arrow (copies I A) (B.prod D) where
  l := (f.l.comp (total I A.left)).prod 0
  m := (f.m.comp (total I A.mid)).prod 0
  comm x := Prod.ext (f.total_comm I x.1 x.2) (map_zero D.d).symm

abbrev rest (W : Window R) := Window.family (fun _ : I => W)

def reorder : (f.row I D).fibre.mid →ₗ[R] (f.fibre.prod ((rest I A).prod D)).mid :=
  { toFun := fun x => ((total I A.mid x.1, x.2.1), (x.1.2, x.2.2))
    map_add' := fun x y => Prod.ext
      (Prod.ext (map_add (total I A.mid) x.1 y.1) rfl) rfl
    map_smul' := fun r x => Prod.ext
      (Prod.ext (map_smul (total I A.mid) r x.1) rfl) rfl }

theorem row_cycle (x : A.mid) (w : I → A.mid) (y : B.mid) (z : D.mid) :
    (f.row I D).fibre.d ((x,w),(y,z)) = 0 ↔
    (A.d x = 0 ∧ ∀ i, A.d (w i) = 0) ∧
    f.m (x + ∑ i, w i) = B.d y ∧ D.d z = 0 := by
  refine ((f.row I D).fibre_cycles (x,w) (y,z)).trans ?_
  change ((A.d x, fun i => A.d (w i)) = (0,0)) ∧
    (f.m (x + ∑ i, w i), (0 : D.right)) = (B.d y,D.d z) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, show (0 : D.right) = D.d z ↔ D.d z = 0 from eq_comm]
  simp only [funext_iff, Pi.zero_apply]

omit [Fintype I] in
theorem reord_cycle (x : A.mid) (w : I → A.mid) (y : B.mid) (z : D.mid) :
    (f.fibre.prod ((rest I A).prod D)).d ((x,y),(w,z)) = 0 ↔
    (A.d x = 0 ∧ f.m x = B.d y) ∧ (∀ i, A.d (w i) = 0) ∧ D.d z = 0 := by
  change (f.fibre.d (x,y), ((fun i => A.d (w i)), D.d z)) = (0,(0,0)) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, fibre_cycles]
  simp only [funext_iff, Pi.zero_apply]

theorem reorder_closed (x : A.mid) (w : I → A.mid) (y : B.mid) (z : D.mid)
    (h : (f.row I D).fibre.d ((x,w),(y,z)) = 0) :
    (f.fibre.prod ((rest I A).prod D)).d (f.reorder I D ((x,w),(y,z))) = 0 := by
  obtain ⟨⟨hx,hw⟩,hy,hz⟩ := (f.row_cycle I D _ _ _ _).mp h
  apply (f.reord_cycle I D (x + ∑ i, w i) w y z).mpr
  refine ⟨⟨?_,hy⟩,hw,hz⟩
  simp [map_sum, hx, hw]

theorem reorder_onto (x : A.mid) (w : I → A.mid) (y : B.mid) (z : D.mid)
    (h : (f.fibre.prod ((rest I A).prod D)).d ((x,y),(w,z)) = 0) :
    ∃ v, (f.row I D).fibre.d v = 0 ∧ f.reorder I D v = ((x,y),(w,z)) := by
  obtain ⟨⟨hx,hy⟩,hw,hz⟩ := (f.reord_cycle I D _ _ _ _).mp h
  refine ⟨((x - ∑ i, w i,w),(y,z)),?_,?_⟩
  · apply (f.row_cycle I D _ _ _ _).mpr
    simp [map_sum, hx, hw, hy, hz]
  · exact Prod.ext (Prod.ext (sub_add_cancel _ _) rfl) rfl

theorem reorder_boundary (x : A.mid) (w : I → A.mid) (y : B.mid) (z : D.mid) :
    (∃ v, (f.fibre.prod ((rest I A).prod D)).u v = f.reorder I D ((x,w),(y,z))) ↔
    ∃ v, (f.row I D).fibre.u v = ((x,w),(y,z)) := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩
    have ha : A.u a = x + ∑ i, w i := congrArg (fun t => t.1.1) h
    have hb : f.l a - B.u b = y := congrArg (fun t => t.1.2) h
    have hc : (fun i => A.u (c i)) = w := congrArg (fun t => t.2.1) h
    have hd : D.u d = z := congrArg (fun t => t.2.2) h
    let g : I → A.left := c
    refine ⟨((a - ∑ i, g i,g),(b,-d)),Prod.ext (Prod.ext ?_ hc) (Prod.ext ?_ ?_)⟩
    · change A.u (a - ∑ i, g i) = x
      rw [map_sub, ha, map_sum]
      rw [sum_congr rfl (show ∀ i ∈ univ, A.u (g i) = w i from fun i _ => congrFun hc i),
        add_sub_cancel_right]
    · change f.l (a - ∑ i, g i + ∑ i, g i) - B.u b = y
      rw [sub_add_cancel, hb]
    · change 0 - D.u (-d) = z
      rw [map_neg, zero_sub, neg_neg, hd]
  · rintro ⟨⟨⟨a,c⟩,⟨b,d⟩⟩,h⟩
    let g : I → A.left := c
    have ha : A.u a = x := congrArg (fun t => t.1.1) h
    have hc : (fun i => A.u (g i)) = w := congrArg (fun t => t.1.2) h
    have hb : f.l (a + ∑ i, g i) - B.u b = y := congrArg (fun t => t.2.1) h
    have hd : 0 - D.u d = z := congrArg (fun t => t.2.2) h
    refine ⟨((a + ∑ i, g i,b),(g,-d)),Prod.ext (Prod.ext ?_ hb) (Prod.ext hc ?_)⟩
    · change A.u (a + ∑ i, g i) = x + ∑ i, w i
      rw [map_add, ha, map_sum]
      exact congrArg (x + ·) (sum_congr rfl (fun i _ => congrFun hc i))
    · change D.u (-d) = z
      rw [map_neg, ← hd, zero_sub]

def reorderIso :
    (f.row I D).fibre.H ≃ₗ[R] (f.fibre.prod ((rest I A).prod D)).H :=
  (f.row I D).fibre.byMap _ (f.reorder I D)
    (by
      rintro ⟨⟨x,w⟩,⟨y,z⟩⟩ h
      exact f.reorder_closed I D x w y z h)
    (by
      rintro ⟨⟨x,y⟩,⟨w,z⟩⟩ h
      obtain ⟨v,hv,he⟩ := f.reorder_onto I D x w y z h
      refine ⟨v,0,hv,?_⟩
      rw [map_zero,add_zero]
      exact he)
    (by
      rintro ⟨⟨x,w⟩,⟨y,z⟩⟩ _
      exact f.reorder_boundary I D x w y z)

/-- A single copy receives the sum, and all the other source and
target copies contribute unchanged cohomology. -/
def rowIso : (f.row I D).fibre.H ≃ₗ[R] f.fibre.H × ((I → A.H) × D.H) :=
  (f.reorderIso I D).trans
    ((Window.prodIso _ _).trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
      ((Window.prodIso _ _).trans (LinearEquiv.prodCongr
        (Window.familyIso (fun _ : I => A)) (LinearEquiv.refl _ _)))))

end Arrow
end Cohomology

end LieVertices

end
end CommutingLifts
