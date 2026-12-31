module
public import CommutingLifts.LieVerticesRelativeJoin

/-!
# Naturality for every symmetry stabilizing the intermediate subspace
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

theorem top_ext {f g : top R A E Y} (he : ∀ a, Chamber E Y a → f.val a = g.val a) :
    f = g := by
  apply Subtype.ext
  funext a
  by_cases ha : Chamber E Y a
  · exact he a ha
  · have hz (z : top R A E Y) : z.val a = 0 :=
      Classical.byContradiction fun hn => ha ((mem_top.mp z.property).support hn)
    rw [hz,hz]

def coeffMap (E Y : P) (e : A →ₗ[R] B) : top R A E Y →ₗ[R] top R B E Y where
  toFun f := ⟨fun a => e (f.val a),by
    have hf := mem_top.mp f.property
    apply mem_top.mpr
    constructor
    · intro a hn
      exact hf.support (fun h => hn (by simp [h]))
    · intro a b
      rw [← map_sum,hf.panel,map_zero]⟩
  map_add' f g := Subtype.ext (funext fun a => map_add e (f.val a) (g.val a))
  map_smul' r f := Subtype.ext (funext fun a => map_smul e r (f.val a))

def coeffEquiv (E Y : P) (e : A ≃ₗ[R] B) : top R A E Y ≃ₗ[R] top R B E Y :=
  { coeffMap E Y e.toLinearMap with
    invFun := coeffMap E Y e.symm.toLinearMap
    left_inv := fun f => Subtype.ext (funext fun a => e.symm_apply_apply (f.val a))
    right_inv := fun g => Subtype.ext (funext fun a => e.apply_symm_apply (g.val a)) }

theorem Motion.join_natural (m : Motion E Y) (hm : m.perm D = D)
    (hy : Y ≤ D) (hd : D ≤ E) (f : top R A E Y) :
    join R A hy hd (m.pull R A f) =
      coeffEquiv E D ((m.lower hm).pull R A)
        ((m.upper hm).pull R _ (join R A hy hd f)) := by
  apply top_ext
  intro a ha
  apply top_ext
  intro b hb
  have ha' : Chamber E D (a.map m.perm) := ((m.upper hm).chamber a).mpr ha
  have hb' : Chamber D Y (b.map m.perm) := ((m.lower hm).chamber b).mpr hb
  rw [join_apply hy hd _ ha hb]
  change f.val ((a ++ raiseBy (finish ⊥ a) b).map m.perm) =
    ((join R A hy hd f).val (a.map m.perm)).val (b.map m.perm)
  have hfin := m.finish_map ⊥ a
  rw [map_bot] at hfin
  rw [join_apply hy hd f ha' hb',List.map_append,m.raise_map,hfin]

end
end CommutingLifts.LieVertices.Relative
