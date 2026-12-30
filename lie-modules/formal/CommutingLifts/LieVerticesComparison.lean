module
public import CommutingLifts.LieVerticesFibre

/-!
# Replacing the middle cochain complex by inflated cochains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cohomology

variable {R : Type} [CommRing R] {A B C : Window R}

/-- A comparison in adjacent degrees. The first two homological
hypotheses give the comparison in the central degree. -/
structure Replacement (C A : Window R) where
  l : C.left →ₗ[R] A.left
  m : C.mid →ₗ[R] A.mid
  comm : ∀ x, m (C.u x) = A.u (l x)
  cycle : ∀ x, C.d x = 0 → A.d (m x) = 0
  onto : ∀ a, A.d a = 0 → ∃ x z, C.d x = 0 ∧ m x + A.u z = a
  reflect : ∀ x, C.d x = 0 → ∀ z, A.u z = m x → ∃ y, C.u y = x

namespace Arrow

variable (f : Arrow A B) (e : Replacement C A)

def pull : Arrow C B where
  l := f.l.comp e.l
  m := f.m.comp e.m
  comm y := by simp [e.comm, f.comm]

/-- This follows from surjectivity on cohomology one degree earlier:
a cohomologous representative also has cohomologous image. -/
def Earlier : Prop :=
  ∀ z, A.u z = 0 → ∃ a b, C.u a = 0 ∧ f.l z = f.l (e.l a) + B.u b

def replace (prev : f.Earlier e) :
    (f.pull e).fibre.H ≃ₗ[R] f.fibre.H :=
  (f.pull e).fibre.byMap f.fibre (e.m.prodMap LinearMap.id) (by
    rintro ⟨x,y⟩ h
    have hx := ((f.pull e).fibre_cycles x y).mp h
    exact (f.fibre_cycles _ _).mpr ⟨e.cycle x hx.1,hx.2⟩) (by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := (f.fibre_cycles _ _).mp h
    obtain ⟨a,z,ha,hz⟩ := e.onto x hx
    refine ⟨(a, y - f.l z),(z,0),?_,?_⟩
    · apply ((f.pull e).fibre_cycles _ _).mpr
      refine ⟨ha,?_⟩
      change f.m (e.m a) = B.d (y - f.l z)
      rw [← hz, map_add, f.comm] at hy
      rw [map_sub, ← hy, add_sub_cancel_right]
    · apply Prod.ext
      · exact hz
      · change y - f.l z + (f.l z - B.u 0) = y
        simp) (by
    rintro ⟨x,y⟩ h
    have hc := ((f.pull e).fibre_cycles _ _).mp h
    constructor
    · rintro ⟨⟨v,w⟩,hw⟩
      have hv : A.u v = e.m x := congrArg Prod.fst hw
      have he : f.l v - B.u w = y := congrArg Prod.snd hw
      obtain ⟨t,ht⟩ := e.reflect x hc.1 v hv
      obtain ⟨a,b,ha,hb⟩ := prev (v - e.l t) (by
        rw [map_sub, hv, ← e.comm, ht, sub_self])
      refine ⟨(a+t, w-b), Prod.ext ?_ ?_⟩
      · change C.u (a+t) = x
        rw [map_add, ha, ht, zero_add]
      · change f.l (e.l (a+t)) - B.u (w-b) = y
        rw [map_sub, sub_eq_iff_eq_add] at hb
        rw [map_add, map_add, map_sub, ← he, hb]
        abel
    · rintro ⟨⟨a,b⟩,he⟩
      have ha : C.u a = x := congrArg Prod.fst he
      have hb : f.l (e.l a) - B.u b = y := congrArg Prod.snd he
      exact ⟨(e.l a,b),Prod.ext ((e.comm a).symm.trans (congrArg e.m ha)) hb⟩)

end Arrow
end Cohomology

end LieVertices

end
end CommutingLifts
