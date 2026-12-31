module
public import CommutingLifts.LieVerticesRelativeProjection

/-!
# The unique first crossing and its two pieces
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

def Inside (H : P) (a : List P) := ∀ z ∈ a, z ≤ H

omit [OrderBot P] [Geometry P] in
theorem inside_append : Inside H (a ++ b) ↔ Inside H a ∧ Inside H b := by
  simp [Inside,List.mem_append,or_imp,forall_and]

omit [OrderBot P] [Geometry P] in
theorem inside_cons : Inside H (x :: a) ↔ x ≤ H ∧ Inside H a := by
  simp [Inside]

omit [OrderBot P] [Geometry P] in
theorem Inside.bound (ha : Inside H a) (hx : x ≤ H) : finish x a ≤ H := by
  induction a generalizing x with
  | nil => exact hx
  | cons y a ih =>
    obtain ⟨hy,hb⟩ := inside_cons.mp ha
    exact ih hb hy

omit [OrderBot P] [Geometry P] in
theorem first_outside (h : ¬ Inside H a) :
    ∃ b x c, a = b ++ x :: c ∧ Inside H b ∧ ¬ x ≤ H := by
  induction a with
  | nil => exact (h (by simp [Inside])).elim
  | cons y a ih =>
    by_cases hy : y ≤ H
    · obtain ⟨b,x,c,he,hb,hx⟩ := ih (fun h' => h (inside_cons.mpr ⟨hy,h'⟩))
      exact ⟨y::b,x,c,by rw [he,List.cons_append],inside_cons.mpr ⟨hy,hb⟩,hx⟩
    · exact ⟨[],y,a,rfl,by simp [Inside],hy⟩

omit [OrderBot P] [Geometry P] in
theorem first_unique (ha : Inside H a) (hb : Inside H b) (hx : ¬x ≤ H) (hy : ¬y ≤ H)
    (he : a ++ x :: s = b ++ y :: t) : a = b ∧ x = y ∧ s = t := by
  rcases List.append_eq_append_iff.mp he with ⟨d,rfl,hd⟩|⟨d,rfl,hd⟩
  · cases d with
    | nil => simpa using hd
    | cons z d =>
      obtain ⟨rfl,_⟩ := List.cons.inj hd
      exact (hx (inside_cons.mp (inside_append.mp hb).2).1).elim
  · cases d with
    | nil => simpa [eq_comm] using hd
    | cons z d =>
      obtain ⟨rfl,_⟩ := List.cons.inj hd
      exact (hy (inside_cons.mp (inside_append.mp ha).2).1).elim

structure Chart (E H Y : P) (a : List P) (x : P) (b : List P) : Prop where
  rise : Rise E H (finish ⊥ a) x
  small : Chamber H Y (a ++ b)

theorem Chart.inside (hg : Chart E H Y a x b) : Inside H a := by
  intro z hz
  have hw := (walk_append _ _ _ _ _).mp hg.small.walk |>.1
  exact (hw.bounds hz).2.trans (hw.end_le bot_le)

theorem Chart.interval (hg : Chart E H Y a x b) (hz : z ∈ b) :
    x ⊓ H ≤ z ∧ z ≤ H := by
  obtain ⟨ha,hb⟩ := (walk_append _ _ _ _ _).mp hg.small.walk
  exact ⟨hg.rise.2.le.trans (hb.bounds hz).1,
    (hb.bounds hz).2.trans (hb.end_le (ha.end_le bot_le))⟩

theorem Cut.split_unique (h : Cut E H) (ha : Chart E H Y a x b) (hc : Chart E H Y c y s)
    (he : splice a x b = splice c y s) : a = c ∧ x = y ∧ b = s := by
  obtain ⟨rfl,rfl,hb⟩ := first_unique ha.inside hc.inside ha.rise.1.2 hc.rise.1.2 he
  obtain ⟨hw,h₁⟩ := (walk_append _ _ _ _ _).mp ha.small.walk
  have h₂ := ((walk_append _ _ _ _ _).mp hc.small.walk).2
  have hu := ha.rise.1
  have hq := ha.rise.2.le
  have hm := hw.end_le bot_le
  exact ⟨rfl,rfl,by rw [← h.project_raise hu hq hm h₁,hb,h.project_raise hu hq hm h₂]⟩

theorem Cut.exists_chart (h : Cut E H) (hy : Y ≤ H) (hg : Chamber E Y s) :
    ∃ a x b, Chart E H Y a x b ∧ s = splice a x b := by
  obtain ⟨a,x,b,rfl,ha,hx⟩ := first_outside
    (H := H) (a := s) (fun hi => hg.escapes h hy (hi.bound bot_le))
  obtain ⟨hr,hb,he⟩ := h.split hy (ha.bound bot_le) hx hg
  exact ⟨a,x,project H b,⟨hr,hb⟩,by rw [Relative.splice,he]⟩

end
end CommutingLifts.LieVertices.Relative
