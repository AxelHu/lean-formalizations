module
public import CommutingLifts.LieVerticesRelativeTruncation

/-!
# The same reconstruction without the terminal equation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

open Translations


variable {w : P → List P → A}

structure OpenRows (E H Y : P) (w : P → List P → A) : Prop where
  rows : Rows E H Y w
  interiors (l : P) : Interior H Y (w l)

theorem OpenRows.zero (hg : OpenRows E H Y w) (x : P) (a : List P) (v : P) (b : List P) :
    (∑ t, ∑ l, if l ≤ x then w l (a ++ t :: v :: b) else 0) = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  by_cases hl : l ≤ x
  · simpa only [ite_eq_left hl] using (hg.interiors l).panel a v b
  · simp [hl]

theorem OpenRows.left (hg : OpenRows E H Y w) (a : List P) (v : P)
    (b : List P) (x : P) (c : List P) :
    ∑ t, across E H w (a ++ t :: v :: b) x c = 0 := by
  simp only [across,List.length_append,List.length_cons,finish_append,finish_cons,
    List.append_assoc,List.cons_append]
  split
  · rw [← smul_sum,hg.zero,smul_zero]
  · simp

theorem OpenRows.right (hg : OpenRows E H Y w) (a : List P) (x : P)
    (b : List P) (v : P) (c : List P) :
    ∑ t, across E H w a x (b ++ t :: v :: c) = 0 := by
  simp only [across,← List.append_assoc]
  split
  · rw [← smul_sum,hg.zero,smul_zero]
  · simp

theorem Cut.read_open (h : Cut E H) (hg : OpenRows E H Y w) :
    read E H Y (extend E H Y w) = w := by
  rw [read,extend,h.load_assemble (across_sound hg.rows),h.front_across hg.rows]

theorem Cut.open_extension (h : Cut E H) (hy : Y ≤ H) (hg : OpenRows E H Y w) :
    Interior E Y (extend E H Y w) := by
  let f := extend E H Y w
  have hf : OnFlags E Y f := h.assemble_on hy _
  have he : load E H Y f = across E H w := h.load_assemble (across_sound hg.rows)
  refine ⟨hf,?_⟩
  intro a v b
  by_cases hn : ∀ t, f (a ++ t :: v :: b) = 0
  · exact sum_eq_zero (fun t _ => hn t)
  obtain ⟨t,ht⟩ := not_forall.mp hn
  have hg' := hf ht
  by_cases ha : Inside H a
  · have hw := (walk_insert.mp hg'.walk).2.2
    obtain ⟨hv,hw'⟩ := walk_cons.mp hw
    by_cases hi : v ≤ H
    · have hx : ¬Inside H b := by
        intro hi'
        apply hg'.escapes h hy
        rw [finish_append,finish_cons,finish_cons]
        exact hi'.bound hi
      obtain ⟨c,x,s,rfl,hc,hx'⟩ := first_outside hx
      obtain ⟨_,hs,ht'⟩ := walk_insert.mp hw'
      have hside : Side E H x := ⟨hs.high,hx'⟩
      obtain ⟨hp,he'⟩ := h.project_window hside le_rfl ht' hs.high
      have hl := h.left_sum hy hf ha hi hc hside hp
      rw [he,he',hg.left] at hl
      exact hl.symm
    · have hside : Side E H v := ⟨hv.high,hi⟩
      obtain ⟨hp,hv'⟩ := h.project_window hside le_rfl hw' hv.high
      have hl := h.mixed_sum hy hf ha hside hp
      rw [he,hv',h.across_mixed hg.rows _ _ _ ha hside] at hl
      exact hl.symm
  · obtain ⟨a,x,c,rfl,hi,hx⟩ := first_outside ha
    have hw := hg'.walk
    rw [List.append_assoc,List.cons_append] at hw
    obtain ⟨_,hs,hz⟩ := walk_insert.mp hw
    obtain ⟨hw',ht',hu⟩ := walk_insert.mp hz
    have hside : Side E H x := ⟨hs.high,hx⟩
    obtain ⟨hc,hc'⟩ := h.project_window hside le_rfl hw' hs.high
    obtain ⟨hd,hd'⟩ := h.project_window hside (hw'.le_end.trans ht'.le) hu ht'.high
    have hl := h.right_sum hy hf hi hside hc hd
    rw [he,hc',hd'] at hl
    change (∑ t, across E H w a x (project H c ++ t :: (v ⊓ H) :: project H b)) = _ at hl
    rw [hg.right] at hl
    exact hl.symm

end
end CommutingLifts.LieVertices.Relative
