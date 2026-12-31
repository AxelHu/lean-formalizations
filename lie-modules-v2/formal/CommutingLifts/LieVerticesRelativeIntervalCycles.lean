module
public import CommutingLifts.LieVerticesRelativeInterval

/-!
# Reading flags through an interval commutes with every face equation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P Q : Type} [Lattice P] [OrderBot P] [Geometry P]
    [Lattice Q] [OrderBot Q] [OrderTop Q] [Geometry Q]
    {E Y x : P} {D u v : Q} {a b : List P} {s t : List Q}

namespace Interval

variable (c : Interval E Q) [Fintype P] [Fintype Q] {A : Type} [AddCommGroup A]


theorem panel {f : List P → A} (hf : OnFlags E Y f) (s t : List Q) :
    (∑ v : Q, f ((s ++ v :: t).map c.up)) =
    ∑ x : P, f (s.map c.up ++ x :: t.map c.up) := by
  refine transport_sum c.up c.down ?_ ?_
  · exact fun v _ => ⟨c.left v,by rw [List.map_append,List.map_cons]⟩
  · intro x hx
    have he := c.right ((hf hx).inside x (by simp))
    exact ⟨he,by rw [List.map_append,List.map_cons,he]⟩

theorem pull_cycle (h : c.up D = Y) {f : List P → A} (hf : Cycle E Y f) :
    Cycle ⊤ D (fun s => f (s.map c.up)) :=
  ⟨fun _ hn => (c.chamber h).mp (hf.support hn),
    fun s t => (c.panel hf.support s t).trans (hf.panel _ _)⟩

def push (g : List Q → A) (a : List P) := if Inside E a then g (a.map c.down) else 0

omit [Fintype P] [Fintype Q] in
theorem push_apply (g : List Q → A) (s : List Q) : c.push g (s.map c.up) = g s := by
  rw [push,ite_eq_left (c.into s),c.down_up]

theorem push_cycle (h : c.up D = Y) {g : List Q → A} (hg : Cycle ⊤ D g) :
    Cycle E Y (c.push g) := by
  have hf : OnFlags E Y (c.push g) := by
    intro a hn
    have hi : Inside E a := Classical.byContradiction (fun he => hn (ite_eq_right he))
    rw [push,ite_eq_left hi] at hn
    have hh := (c.chamber h).mpr (hg.support hn)
    rwa [c.up_down hi] at hh
  refine ⟨hf,?_⟩
  intro a b
  by_cases hz : ∀ x, c.push g (a ++ x :: b) = 0
  · exact sum_eq_zero fun _ _ => hz _
  obtain ⟨x,hx⟩ := not_forall.mp hz
  obtain ⟨ha,hb⟩ := inside_append.mp (hf hx).inside
  have he := c.panel hf (a.map c.down) (b.map c.down)
  simp_rw [c.push_apply] at he
  rw [c.up_down ha,c.up_down (inside_cons.mp hb).2,hg.panel] at he
  exact he.symm

def read (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : c.up D = Y) : top R A E Y ≃ₗ[R] top R A ⊤ D where
  toFun f := ⟨fun s => f.val (s.map c.up),c.pull_cycle h (mem_top.mp f.property)⟩
  invFun g := ⟨c.push g.val,c.push_cycle h (mem_top.mp g.property)⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change c.push (fun s => f.val (s.map c.up)) a = f.val a
    by_cases hi : Inside E a
    · rw [push,ite_eq_left hi,c.up_down hi]
    rw [push,ite_eq_right hi]
    exact Classical.byContradiction fun hn =>
      hi ((mem_top.mp f.property).support (Ne.symm hn)).inside
  right_inv g := Subtype.ext (funext (c.push_apply g.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_at {R : Type} [CommRing R] [Module R A] (h : c.up D = Y)
    (f : top R A E Y) (s : List Q) : (c.read R A h f).val s = f.val (s.map c.up) := rfl

end Interval

end
end CommutingLifts.LieVertices.Relative
