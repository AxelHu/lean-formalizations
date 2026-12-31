module
public import CommutingLifts.LieVerticesRelativeReading

/-!
# Passing a linear equivalence through a line exact sequence
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

variable {B : Type} [AddCommGroup B] [Module R B] {D : P}

def throughKernel (E : P) (e : top R A H Y ≃ₗ[R] top R B H D) :
    LinearMap.ker (augment R A Y E H) ≃ₗ[R] LinearMap.ker (augment R B D E H) where
  toFun g := ⟨fun l => e (g.val l),by
    change ∑ l, e (g.val l) = 0
    have hh : ∑ l, g.val l = 0 := g.property
    rw [← map_sum,hh,map_zero]⟩
  invFun g := ⟨fun l => e.symm (g.val l),by
    change ∑ l, e.symm (g.val l) = 0
    have hh : ∑ l, g.val l = 0 := g.property
    rw [← map_sum,hh,map_zero]⟩
  left_inv g := Subtype.ext (funext fun l => e.symm_apply_apply (g.val l))
  right_inv g := Subtype.ext (funext fun l => e.apply_symm_apply (g.val l))
  map_add' g f := Subtype.ext (funext fun l => map_add e (g.val l) (f.val l))
  map_smul' r g := Subtype.ext (funext fun l => map_smul e r (g.val l))

def stepEquiv (h : Cut E H) (hy : Y ≤ H) (hd : D ≤ H)
    (e : top R A H Y ≃ₗ[R] top R B H D) : top R A E Y ≃ₗ[R] top R B E D :=
  (lineEquiv R A h hy).trans ((throughKernel E e).trans (lineEquiv R B h hd).symm)

theorem stepEquiv_read (h : Cut E H) (hy : Y ≤ H) (hd : D ≤ H)
    (e : top R A H Y ≃ₗ[R] top R B H D) (f : top R A E Y) (l : Sections E H) :
    restrictLine R B h hd (stepEquiv h hy hd e f) l =
      e (restrictLine R A h hy f l) := by
  have he := (lineEquiv R B h hd).apply_symm_apply (throughKernel E e (lineEquiv R A h hy f))
  exact congrArg (fun g : LinearMap.ker (augment R B D E H) => g.val l) he

omit [Fintype P] in
theorem empty_only (hc : Chamber E E a) : a = [] := by
  have hh := hc.length
  exact List.length_eq_zero_iff.mp (by omega)

def emptyEquiv (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (E : P) :
    A ≃ₗ[R] top R A E E where
  toFun u := ⟨fun a => if a = [] then u else 0, by
    apply mem_top.mpr
    constructor
    · intro a hn
      have ha : a = [] := Classical.byContradiction fun he => hn (ite_eq_right he)
      subst a
      exact ⟨by trivial,by simp⟩
    · intro a b
      simp⟩
  invFun f := f.val []
  left_inv _ := by simp
  right_inv f := by
    apply Subtype.ext
    funext a
    change (if a = [] then f.val [] else 0) = f.val a
    split
    next he => rw [he]
    next he =>
      by_contra hn
      exact he (empty_only ((mem_top.mp f.property).support (Ne.symm hn)))
  map_add' _ _ := by
    apply Subtype.ext
    funext a
    simp only [Submodule.coe_add,Pi.add_apply]
    split <;> simp
  map_smul' _ _ := by
    apply Subtype.ext
    funext a
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply]
    split <;> simp

end
end CommutingLifts.LieVertices.Relative
