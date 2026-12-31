module
public import CommutingLifts.LieVerticesRelativeIteration

/-!
# The relative join by induction, canonical on chambers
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

variable {D : P}

def Compatible (e : top R A E Y ≃ₗ[R] top R (top R A D Y) E D) :=
  ∀ (f : top R A E Y) (a b : List P), Chamber E D a → Chamber D Y b →
    ((e f).val a).val b = f.val (a ++ raiseBy (finish ⊥ a) b)

omit [Fintype P] in
theorem inside_raise (ha : Chamber H D a) (hd : D ≤ H) (hb : Chamber D Y b) :
    Inside H (a ++ raiseBy (finish ⊥ a) b) := by
  refine inside_append.mpr ⟨ha.inside,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact sup_le (ha.walk.end_le bot_le) ((hb.inside w hw).trans hd)

theorem step_compatible (h : Cut E H) (hy : Y ≤ H) (hd : D ≤ H)
    {e : top R A H Y ≃ₗ[R] top R (top R A D Y) H D} (he : Compatible e) :
    Compatible (stepEquiv h hy hd e) := by
  intro f a b ha hb
  let g := stepEquiv h hy hd e f
  have hm : (fun t => (g.val t).val b) = paired E D f.val b := by
    apply h.interior_ext hd (evaluate_cycle g b).interior
      (paired_interior (mem_top.mp f.property) D b)
    intro l hl c hc
    let s : Sections E H := ⟨l,hl⟩
    have h₁ := stepEquiv_read h hy hd e f s
    have h₂ : Chamber E D (l :: raiseBy l c) :=
      h.lift_chamber hd (a := []) (b := c) hl.rise hc
    have h₃ : g.val (l :: raiseBy l c) = (e (restrictLine R A h hy f s)).val c := by
      have ht := restrict_formula h hd g s hc.inside
      change (restrictLine R _ h hd g s).val c = g.val (l :: raiseBy l c) at ht
      exact ht.symm.trans (congrArg (fun z : top R (top R A D Y) H D => z.val c) h₁)
    change (g.val (l :: raiseBy l c)).val b = _
    rw [paired,ite_eq_left h₂,h₃,he _ _ _ hc hb,
      restrict_formula h hy _ _ (inside_raise hc hd hb),raise_combine]
  exact (congrFun hm a).trans (ite_eq_left ha)

theorem join_exists (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (hy : Y ≤ D) (hd : D ≤ E) :
    ∃ e : top R A E Y ≃ₗ[R] top R (top R A D Y) E D, Compatible e := by
  generalize hr : dim E - dim D = k
  induction k generalizing E with
  | zero =>
    have he := dim_eq hd (by omega)
    subst E
    refine ⟨emptyEquiv R (top R A D Y) D,?_⟩
    intro f a b ha _
    have ht := empty_only ha
    subst a
    change f.val b = f.val ([] ++ raiseBy (finish (⊥ : P) []) b)
    simp [raiseBy]
  | succ k ih =>
    have ht : D < E := lt_of_le_of_ne hd (by rintro rfl; omega)
    obtain ⟨H,h,hh⟩ := cut_above ht
    obtain ⟨e,he⟩ := ih hh (by have := h.gap; omega)
    exact ⟨stepEquiv h (hy.trans hh) hh e,step_compatible h (hy.trans hh) hh he⟩

/-- Coefficients in the second top cycle module are retained integrally. -/
def join (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (hy : Y ≤ D) (hd : D ≤ E) :
    top R A E Y ≃ₗ[R] top R (top R A D Y) E D :=
  (join_exists R A hy hd).choose

theorem join_apply (hy : Y ≤ D) (hd : D ≤ E) (f : top R A E Y)
    (ha : Chamber E D a) (hb : Chamber D Y b) :
    ((join R A hy hd f).val a).val b = f.val (a ++ raiseBy (finish ⊥ a) b) :=
  (join_exists R A hy hd).choose_spec f a b ha hb

end
end CommutingLifts.LieVertices.Relative
