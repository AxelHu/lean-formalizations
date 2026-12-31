module
public import CommutingLifts.LieVerticesToggle

/-!
# Acyclicity of flags avoiding the complement stratum by two monotone ranks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [Lattice D] {l r z : D}

namespace Gap

variable {x y : Chain l r} {a b : D} (g : Gap z x a b)

variable [Fintype D]

def code (a b : D) := (Fintype.card D - size b) * (Fintype.card D + 1) + size a

theorem slack (a : D) : size a < Fintype.card D + 1 :=
  Nat.lt_succ_of_le (card_le_univ _)

theorem code_lt {a b c e : D} (h : e < b) : code a b < code c e := by
  have ha := slack a
  have hb := slack b
  have hs := size_lt h
  have he : Fintype.card D - size b + 1 ≤ Fintype.card D - size e := by omega
  have hk := Nat.mul_le_mul_right (Fintype.card D + 1) he
  rw [Nat.add_mul,one_mul] at hk
  unfold code
  omega

include g in
theorem order {c e : D} (j : Gap z y c e) (h : x.val ⊆ y.val) :
    code a b ≤ code c e ∧ (code a b = code c e → b = e ∧ a = c) := by
  obtain ⟨hb,ha⟩ := g.compare j h
  rcases hb.eq_or_lt with he|he
  · subst e
    rcases (ha rfl).eq_or_lt with h'|h'
    · subst c
      exact ⟨le_rfl,fun _ => ⟨rfl,rfl⟩⟩
    · have hu := size_lt h'
      unfold code
      omega
  · have ht : code a b < code c e := code_lt he
    exact ⟨ht.le,fun u => (ht.ne u).elim⟩

variable (hl : l ≤ z) (hr : z ≤ r)

def rightEnd (hl : l ≤ z) (hr : z ≤ r) (x : Chain l r) (h : EmptyPart l z r x) :=
  (find hl hr h).choose

def leftEnd (hl : l ≤ z) (hr : z ≤ r) (x : Chain l r) (h : EmptyPart l z r x) :=
  (find hl hr h).choose_spec.choose

theorem valid (hx : EmptyPart l z r x) :
    Gap z x (leftEnd hl hr x hx) (rightEnd hl hr x hx) :=
  (find hl hr hx).choose_spec.choose_spec

def voidLayer (hl : l ≤ z) (hr : z ≤ r) : Layer (EmptyPart l z r) where
  key x hx := code (leftEnd hl hr x hx) (rightEnd hl hr x hx)
  point x hx := some (pivot z (leftEnd hl hr x hx) (rightEnd hl hr x hx))
  mono _ _ hx hy h := ((valid hl hr hx).order (valid hl hr hy) h).1
  same _ _ hx hy h e := by
    obtain ⟨h₁,h₂⟩ := ((valid hl hr hx).order (valid hl hr hy) h).2 e
    exact ⟨by rw [h₁,h₂], by simp⟩
  toggle x hx i e := by
    cases Option.some.inj e
    have t := valid hl hr hx
    obtain ⟨y,hy⟩ := t.can_toggle
    have h := t.still_empty hx hy
    obtain ⟨h₁,h₂⟩ := (t.keep hy).unique (valid hl hr h)
    exact ⟨y,h,hy,by rw [h₁,h₂],by rw [h₁,h₂]⟩

end Gap
end Flags

end LieVertices

end
end CommutingLifts
