module
public import CommutingLifts.LieVerticesRelativeIntervalCycles
public import CommutingLifts.LieVerticesRelativeTruncation

/-!
# The truncated relative building in actual quotient coordinates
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


omit [Fintype P] [Fintype Q] in
theorem short (h : c.up D = Y) : Short E Y (s.map c.up) ↔ Short ⊤ D s := by
  have hw := c.walk (u := ⊥) (s := s) h
  rw [c.low] at hw
  have he : dim E = dim (⊤ : Q) := c.high ▸ c.preserve ⊤
  have hd : dim Y = dim D := h ▸ c.preserve D
  exact ⟨fun z => ⟨hw.mp z.walk,by simpa only [he,hd,List.length_map] using z.length⟩,
    fun z => ⟨hw.mpr z.walk,by simpa only [he,hd,List.length_map] using z.length⟩⟩

theorem shortPanel {f : List P → A} (hf : ∀ ⦃a⦄, f a ≠ 0 → Inside E a) (s t : List Q) :
    (∑ v : Q, f ((s ++ v :: t).map c.up)) =
    ∑ x : P, f (s.map c.up ++ x :: t.map c.up) := by
  refine transport_sum c.up c.down ?_ ?_
  · exact fun v _ => ⟨c.left v,by rw [List.map_append,List.map_cons]⟩
  · intro x hx
    have he := c.right (hf hx x (by simp))
    exact ⟨he,by rw [List.map_append,List.map_cons,he]⟩

theorem lift_short (h : c.up D = Y) {g : List Q → A} (hg : ShortCycle ⊤ D g) :
    ShortCycle E Y (c.push g) := by
  have hf {a : List P} (hn : c.push g a ≠ 0) : Short E Y a := by
    have hi : Inside E a := Classical.byContradiction (fun he => hn (ite_eq_right he))
    rw [push,ite_eq_left hi] at hn
    have hh := (c.short h).mpr (hg.support hn)
    rwa [c.up_down hi] at hh
  refine ⟨fun _ hn => hf hn,?_⟩
  intro a b
  by_cases hz : ∀ x, c.push g (a ++ x :: b) = 0
  · exact sum_eq_zero fun _ _ => hz _
  obtain ⟨x,hx⟩ := not_forall.mp hz
  obtain ⟨ha,hb⟩ := inside_append.mp (hf hx).inside
  have he := c.shortPanel (f := c.push g) (fun _ hn => (hf hn).inside) (a.map c.down) (b.map c.down)
  simp_rw [c.push_apply] at he
  rw [c.up_down ha,c.up_down (inside_cons.mp hb).2,hg.panel] at he
  exact he.symm

theorem lower_short (h : c.up D = Y) {f : List P → A} (hf : ShortCycle E Y f) :
    ShortCycle ⊤ D (fun s => f (s.map c.up)) :=
  ⟨fun _ hn => (c.short h).mp (hf.support hn),
    fun s t => (c.shortPanel (f := f) (fun _ hn => (hf.support hn).inside) s t).trans
      (hf.panel _ _)⟩

def readShort (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : c.up D = Y) : truncated R A E Y ≃ₗ[R] truncated R A ⊤ D where
  toFun f := ⟨fun s => f.val (s.map c.up),c.lower_short h f.property⟩
  invFun g := ⟨c.push g.val,c.lift_short h g.property⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change c.push (fun s => f.val (s.map c.up)) a = f.val a
    by_cases hi : Inside E a
    · rw [push,ite_eq_left hi,c.up_down hi]
    rw [push,ite_eq_right hi]
    exact Classical.byContradiction fun hn =>
      hi ((show ShortCycle E Y f.val from f.property).support (Ne.symm hn)).inside
  right_inv g := Subtype.ext (funext (c.push_apply g.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Interval

end
end CommutingLifts.LieVertices.Relative
