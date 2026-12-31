module
public import CommutingLifts.LieVerticesRelativeMixed

/-!
# All and only the top boundary equations in first-crossing coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}
    {F : List P → P → List P → A}

def Window (H x : P) (b : List P) := ∀ z ∈ b, x ⊓ H ≤ z ∧ z ≤ H

structure Balanced (E H : P) (F : List P → P → List P → A) : Prop where
  left (a : List P) (v : P) (b : List P) (x : P) (c : List P) :
    Inside H a → v ≤ H → Inside H b → Side E H x → Window H x c →
    ∑ t, F (a ++ t :: v :: b) x c = 0
  right (a : List P) (x : P) (b c : List P) :
    Inside H a → Side E H x → Window H x b → Window H x c →
    ∑ t, F a x (b ++ t :: c) = 0
  mixed (a : List P) (x : P) (b : List P) :
    Inside H a → Side E H x → Window H x b →
    F (a ++ [x ⊓ H]) x b +
      (∑ z : P, if z ≤ x then F a z ((x ⊓ H) :: b) else 0) = 0
  terminal (a : List P) : Inside H a → ∑ x : P, F a x [] = 0

theorem Cut.balance (h : Cut E H) (hy : Y ≤ H) (hf : Cycle E Y f) :
    Balanced E H (load E H Y f) where
  left _ _ _ _ _ ha hv hb hx hc :=
    (h.left_sum hy hf.support ha hv hb hx hc).trans (hf.panel _ _)
  right _ _ _ _ ha hx hb hc :=
    (h.right_sum hy hf.support ha hx hb hc).trans (hf.panel _ _)
  mixed _ _ _ ha hx hb :=
    (h.mixed_sum hy hf.support ha hx hb).trans (hf.panel _ _)
  terminal _ ha := (h.end_sum hy hf.support ha).trans (hf.panel _ _)

omit [Fintype P] in
theorem Cut.project_window (h : Cut E H) (hx : Side E H x) (hy : x ≤ y)
    (ha : Walk E Y y a) (he : y ≤ E) :
    Window H x (project H a) ∧ raiseBy x (project H a) = a := by
  have hall (z : P) (hz : z ∈ a) : x ≤ z ∧ z ≤ E :=
    ⟨hy.trans (ha.bounds hz).1,(ha.bounds hz).2.trans (ha.end_le he)⟩
  constructor
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact ⟨inf_le_inf_right _ (hall _ hw).1,inf_le_right⟩
  · rw [raiseBy,project,List.map_map]
    exact map_fixed fun z hz => h.recover hx (hall _ hz).1 (hall _ hz).2

theorem Cut.cycle (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (hb : Balanced E H (load E H Y f)) : Cycle E Y f := by
  refine ⟨hf,?_⟩
  intro a b
  by_cases hn : ∀ t, f (a ++ t :: b) = 0
  · exact sum_eq_zero (fun t _ => hn t)
  obtain ⟨t,ht⟩ := not_forall.mp hn
  have hg := hf ht
  by_cases ha : Inside H a
  · cases b with
    | nil => exact (h.end_sum hy hf ha).symm.trans (hb.terminal a ha)
    | cons v b =>
      have hw := (walk_insert.mp hg.walk).2.2
      obtain ⟨hv,hw'⟩ := walk_cons.mp hw
      by_cases hi : v ≤ H
      · have he : ¬Inside H b := by
          intro hi'
          apply hg.escapes h hy
          rw [finish_append,finish_cons,finish_cons]
          exact hi'.bound hi
        obtain ⟨c,x,s,rfl,hc,hx⟩ := first_outside he
        obtain ⟨_,hs,ht'⟩ := walk_insert.mp hw'
        have hside : Side E H x := ⟨hs.high,hx⟩
        obtain ⟨hp,he'⟩ := h.project_window hside le_rfl ht' hs.high
        have hl := (h.left_sum hy hf ha hi hc hside hp).symm.trans
          (hb.left a v c x _ ha hi hc hside hp)
        rw [he'] at hl
        exact hl
      · have hside : Side E H v := ⟨hv.high,hi⟩
        obtain ⟨hp,he⟩ := h.project_window hside le_rfl hw' hv.high
        have hl := (h.mixed_sum hy hf ha hside hp).symm.trans (hb.mixed a v _ ha hside hp)
        rw [he] at hl
        exact hl
  · obtain ⟨a,x,c,rfl,hi,hx⟩ := first_outside ha
    have hw := hg.walk
    rw [List.append_assoc,List.cons_append] at hw
    obtain ⟨_,hs,hz⟩ := walk_insert.mp hw
    obtain ⟨hw',ht',hu⟩ := walk_insert.mp hz
    have hside : Side E H x := ⟨hs.high,hx⟩
    obtain ⟨hc,hc'⟩ := h.project_window hside le_rfl hw' hs.high
    obtain ⟨hd,hd'⟩ := h.project_window hside (hw'.le_end.trans ht'.le) hu ht'.high
    have hl := (h.right_sum hy hf hi hside hc hd).symm.trans (hb.right a x _ _ hi hside hc hd)
    rw [hc',hd'] at hl
    exact hl

end
end CommutingLifts.LieVertices.Relative
