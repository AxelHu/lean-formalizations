module

public import CommutingLifts.LieVerticesAffineRegularRows

/-!
# Transverse rows give the entire affine module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry Relative.Translations
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

/-- To test avoidance of the distinguished point, it suffices to test words
beginning outside the cut. Deleting the last vertex inside the cut leaves
every later vertex unchanged. -/
theorem through (D : P → Prop) (h : Cut E H) (hf : ShortCycle E ⊥ f)
    (hf' : ∀ ⦃l s⦄, Point E H l → Relative.Inside H s →
      f (l :: raiseBy l s) ≠ 0 → ¬D (finish ⊥ (l :: raiseBy l s)))
    (ha : Relative.Inside H a) (hx : ¬x ≤ H) (hy : D (finish x b)) :
    f (a ++ x :: b) = 0 := by
  induction a using List.reverseRecOn generalizing x b with
  | nil =>
    change f (x :: b) = 0
    by_contra hn
    obtain ⟨hs,hw⟩ := walk_cons.mp (hf.support hn).walk
    have hp : Point E H x := ⟨⟨hs.high,hx⟩,by rw [hs.dim_eq,Geometry.zero]⟩
    have hi : Relative.Inside H (project H b) :=
      fun z h' => ((h.project_window hp.1 le_rfl hw hs.high).1 z h').2
    have he := hf' hp hi
    rw [h.raise_project hp.1 hw] at he
    exact he hn hy
  | append_singleton a v ih =>
    rw [List.append_assoc,List.singleton_append]
    by_contra hn
    obtain ⟨hi,hv⟩ := inside_append.mp ha
    have hs := (walk_cons.mp (walk_insert.mp (hf.support hn).walk).2.2).1
    have hside : Side E H x := ⟨hs.high,hx⟩
    have he := h.intersect hside (hv v (by simp)) hs.le hs.dim_eq
    have hz := hf.panel a (x :: b)
    rw [sum_eq_single v] at hz
    · exact hn hz
    · intro t _ ht
      by_cases hl : t ≤ H
      · by_contra hc
        have hs' := (walk_cons.mp (walk_insert.mp (hf.support hc).walk).2.2).1
        exact ht ((h.intersect hside hl hs'.le hs'.dim_eq).symm.trans he)
      · exact ih hi hl (b := x :: b) hy
    · simp

theorem affine_of_front (h : Cut E H) (hy : Point E H Y)
    (hf : ShortCycle E ⊥ f)
    (hf' : ∀ ⦃l s⦄, Point E H l → Relative.Inside H s →
      f (l :: raiseBy l s) ≠ 0 → ¬Y ≤ finish ⊥ (l :: raiseBy l s)) : Cycle E Y f := by
  apply avoid hy.2 hf
  intro a hn he
  by_cases ha : Relative.Inside H a
  · exact hy.1.2 (he.trans (ha.bound bot_le))
  obtain ⟨c,x,b,rfl,hc,hx⟩ := first_outside ha
  rw [finish_append,finish_cons] at he
  exact hn (through (Y ≤ ·) h hf hf' hc hx he)

theorem front_zero (hy : Point E H Y)
    (hf : Cycle E Y f) (ha : List P) : f (Y :: ha) = 0 := by
  by_contra hn
  have he := (walk_cons.mp (hf.support hn).walk).1.good
  rw [inf_idem] at he
  exact one_ne_zero (hy.2.symm.trans (dim_bot.mpr he))

variable (R : Type) [CommRing R]

theorem row_ext (h : Cut E H) (hy : Point E H Y) (hd : 0 < dim H)
    {u : St R E Y} (hz : ∀ r, row R h hy r u = 0) : u = 0 := by
  have hf := mem_top.mp u.property
  apply Subtype.ext
  refine Cycle.cone_zero hd (h.short_residual (forget hy.2 hf) ?_)
  intro x s hx hs
  by_cases he : x = Y
  · subst x
    exact front_zero hy hf _
  let r : Row E H Y := ⟨x,hx,he⟩
  exact (row_at R h hy r u hs).symm.trans
    (congrArg (fun z : St R H (next H Y r.val) => z.val s) (hz r))

theorem row_surj (h : Cut E H) (hy : Point E H Y)
    (w : ∀ r : Row E H Y, St R H (next H Y r.val)) :
    ∃ u : St R E Y, ∀ r, row R h hy r u = w r := by
  have fill (r : Row E H Y) := ShortCycle.fill (Y := ⊥) bot_le
    (forget (next_atom h hy r) (mem_top.mp (w r).property))
  choose d hd he using fill
  let W (x : P) := if hx : Point E H x ∧ x ≠ Y then d ⟨x,hx⟩ else 0
  have hw : OpenRows E H ⊥ W := by
    constructor
    · intro x a hn
      by_cases hx : Point E H x ∧ x ≠ Y
      · rw [show W x = _ from dite_eq_left hx] at hn
        exact ⟨hx.1,(hd _).support hn⟩
      · simp [W,hx] at hn
    · intro x
      dsimp [W]
      split
      · exact hd _
      · exact ⟨fun _ hn => (hn rfl).elim,fun _ _ _ => by simp⟩
  let v := lastFace (extend E H ⊥ W)
  have hv := (h.open_extension bot_le hw).last
  have hv' : Cycle E Y v := by
    apply affine_of_front h hy hv
    intro x s hx hs hn hle
    rw [h.short_raise bot_le hw hx hs] at hn
    by_cases ht : x = Y
    · simp [lastFace,W,ht] at hn
    let r : Row E H Y := ⟨x,hx,ht⟩
    rw [show W x = d r from dite_eq_left r.property,he] at hn
    rw [finish_raise] at hle
    have hle' := (next_iff h hy hx (hs.bound bot_le)).mpr hle
    have ha := ((mem_top.mp (w r).property).support hn).walk.end_good (by simp)
    rw [inf_eq_right.mpr hle'] at ha
    exact one_ne_zero ((next_atom h hy r).symm.trans (dim_bot.mpr ha))
  refine ⟨⟨v,hv'⟩,fun r => Subtype.ext (funext fun a => ?_)⟩
  change shortRead E H v r.val a = (w r).val a
  by_cases ha : Relative.Inside H a
  · rw [shortRead,ite_eq_left ⟨r.property.1,ha⟩,show v = lastFace (extend E H ⊥ W) from rfl,
      h.short_raise bot_le hw r.property.1 ha,
      show W r.val = d r from dite_eq_left r.property,he]
  · have hz : (w r).val a = 0 := Classical.byContradiction fun hn =>
      ha (((mem_top.mp (w r).property).support hn).inside)
    simp [shortRead,ha,hz]

/-- The affine decomposition is integral and natural by its evaluation formula. -/
def rows (h : Cut E H) (hy : Point E H Y) (hd : 0 < dim H) :
    St R E Y ≃ₗ[R] ∀ r : Row E H Y, St R H (next H Y r.val) :=
  LinearEquiv.ofBijective (LinearMap.pi (row R h hy)) (by
    constructor
    · exact (injective_iff_map_eq_zero _).mpr fun _ hu =>
        row_ext R h hy hd (congrFun hu)
    · exact fun w => (row_surj R h hy w).imp fun _ hu => funext hu)

end
end CommutingLifts.LieVertices.AffineRegular
