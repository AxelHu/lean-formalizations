module
public import CommutingLifts.LieVerticesRelativeOpenRows

/-!
# Reading a truncated cycle on the transverse initial vertices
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


def shortRead (E H : P) (f : List P → A) (x : P) (a : List P) :=
  if Point E H x ∧ Inside H a then f (x :: raiseBy x a) else 0

theorem Cut.short_lower (h : Cut E H) (hy : Y ≤ H) (hf : ShortCycle E Y f) (x : P) :
    ShortCycle H Y (shortRead E H f x) := by
  have hs {a : List P} (ha : shortRead E H f x a ≠ 0) : Point E H x ∧ Inside H a :=
    Classical.byContradiction (fun hn => ha (ite_eq_right hn))
  constructor
  · intro s hn
    obtain ⟨hx,hi⟩ := hs hn
    rw [shortRead,ite_eq_left ⟨hx,hi⟩] at hn
    have hc := hf.support hn
    have hw := h.project_walk hy hx.1 (walk_cons.mp hc.walk).2
    have he : project H (raiseBy x s) = s := by
      rw [project,raiseBy,List.map_map]
      exact map_fixed fun z hz => (h.lift hx.1 (hx.rise.2.le.trans bot_le) (hi z hz)).2
    rw [hx.rise.2,he] at hw
    refine ⟨hw,?_⟩
    have := hc.length
    simp only [List.length_cons,raiseBy,List.length_map] at this
    have := h.gap
    omega
  · intro a b
    by_cases hn : ∀ t, shortRead E H f x (a ++ t :: b) = 0
    · exact sum_eq_zero (fun t _ => hn t)
    obtain ⟨t,ht⟩ := not_forall.mp hn
    obtain ⟨hx,hi⟩ := hs ht
    obtain ⟨ha,hi'⟩ := inside_append.mp hi
    have hb := (inside_cons.mp hi').2
    refine Eq.trans ?_ (hf.panel (x :: raiseBy x a) (raiseBy x b))
    refine transport_sum (x ⊔ ·) (· ⊓ H) ?_ ?_
    · intro u hu
      have hu' := hs hu
      have hl := (inside_cons.mp (inside_append.mp hu'.2).2).1
      refine ⟨(h.lift hx.1 (hx.rise.2.le.trans bot_le) hl).2,?_⟩
      simp only [shortRead,ite_eq_left hu',raise_insert,List.cons_append]
    · intro z hz
      obtain ⟨hw,ht',_⟩ := walk_insert.mp (hf.support hz).walk
      have he := h.recover hx.1 ((hw.bounds (y := x) (by simp)).2.trans ht'.le) ht'.high
      have hi'' : Inside H (a ++ (z ⊓ H) :: b) :=
        inside_append.mpr ⟨ha,inside_cons.mpr ⟨inf_le_right,hb⟩⟩
      refine ⟨he,?_⟩
      simp only [shortRead,ite_eq_left (And.intro hx hi''),raise_insert,List.cons_append,he]

theorem Cut.short_read_last (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (hx : Point E H x) (ha : Inside H a) :
    lastFace (read E H Y f x) a = lastFace f (x :: raiseBy x a) := by
  have hw : Window H x a := fun z hz => ⟨hx.rise.2.le.trans bot_le,ha z hz⟩
  exact h.right_sum hy hf (a := []) (c := []) (by simp [Inside]) hx.1 hw (by simp)

theorem Cut.short_raise (h : Cut E H) {w : P → List P → A} (hy : Y ≤ H)
    (hg : OpenRows E H Y w) (hx : Point E H x) (ha : Inside H a) :
    lastFace (extend E H Y w) (x :: raiseBy x a) = lastFace (w x) a := by
  rw [← h.short_read_last hy (h.open_extension hy hg).support hx ha,h.read_open hg]

end
end CommutingLifts.LieVertices.Relative
