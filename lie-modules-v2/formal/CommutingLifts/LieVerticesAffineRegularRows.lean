module

public import CommutingLifts.LieVerticesRelativeCone

/-!
# The affine row at a point outside a cut
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

omit [Fintype P] in
theorem changeWalk {D : P} (hs : Walk E Y x a) (ha : finish x a ⊓ D = ⊥) :
    Walk E D x a := by
  induction a generalizing x with
  | nil => trivial
  | cons y a ih =>
    obtain ⟨h,h'⟩ := walk_cons.mp hs
    exact ⟨⟨h.le,h.dim_eq,h.high,le_bot_iff.mp
      ((inf_le_inf_right D h'.le_end).trans ha.le)⟩,ih h' ha⟩

theorem forget (hy : dim Y = 1) (hf : Cycle E Y f) : ShortCycle E ⊥ f where
  support := by
    intro a hn
    have hc := hf.support hn
    exact ⟨changeWalk hc.walk (by simp),by have := hc.length; rw [Geometry.zero]; omega⟩
  panel := hf.panel

theorem avoid (hy : dim Y = 1) (hf : ShortCycle E ⊥ f)
    (h : ∀ a, f a ≠ 0 → ¬ Y ≤ finish ⊥ a) : Cycle E Y f where
  support := by
    intro a hn
    have hc := hf.support hn
    exact ⟨changeWalk hc.walk (by rw [inf_comm,atom_inf hy (h a hn)]),by
      have := hc.length
      rw [Geometry.zero] at this
      omega⟩
  panel := hf.panel

/-- One affine hyperplane in homogeneous dual coordinates. -/
abbrev Row (E H Y : P) := {x : P // Point E H x ∧ x ≠ Y}

def next (H Y x : P) := (x ⊔ Y) ⊓ H

omit [Fintype P] in
theorem next_atom (h : Cut E H) (hy : Point E H Y) (r : Row E H Y) :
    dim (next H Y r.val) = 1 := by
  have hx := r.property.1
  have hm := Geometry.modular r.val Y
  have hu := h.diff (hx.1.up le_sup_left (sup_le hx.1.1 hy.1.1))
  rw [atom_inf hx.2 (fun he => r.property.2 (dim_eq he (by rw [hy.2,hx.2]))),
    Geometry.zero,hy.2,hx.2] at hm
  unfold next
  omega

omit [Fintype P] in
theorem next_iff (h : Cut E H) (hy : Point E H Y) (hx : Point E H x)
    (ha : u ≤ H) : next H Y x ≤ u ↔ Y ≤ x ⊔ u := by
  constructor
  · intro hz
    exact (le_sup_right (a := x) (b := Y)).trans
      ((h.recover hx.1 le_sup_left (sup_le hx.1.1 hy.1.1)).ge.trans
        (sup_le_sup_left hz _))
  · intro hz
    exact (inf_le_inf_right _ (sup_le le_sup_left hz)).trans
      (h.lift hx.1 (hx.rise.2.le.trans bot_le) ha).2.le

omit [Fintype P] [Geometry P] in
theorem finish_raise (x : P) (s : List P) :
    finish ⊥ (x :: raiseBy x s) = x ⊔ finish ⊥ s := by
  cases s using List.reverseRecOn with
  | nil => simp [raiseBy]
  | append_singleton s y => simp [raiseBy,finish_append]

theorem row_cycle (h : Cut E H) (hy : Point E H Y) (hf : Cycle E Y f)
    (r : Row E H Y) : Cycle H (next H Y r.val) (shortRead E H f r.val) := by
  apply avoid (next_atom h hy r) (h.short_lower bot_le (forget hy.2 hf) _)
  intro s hn hle
  rw [shortRead] at hn
  split at hn
  next hr =>
    have he := (hf.support hn).walk.end_good (by simp)
    rw [finish_raise,inf_eq_right.mpr ((next_iff h hy hr.1 (hr.2.bound bot_le)).mp hle)] at he
    exact one_ne_zero (hy.2.symm.trans (dim_bot.mpr he))
  next => contradiction

variable (R : Type) [CommRing R]

def row (h : Cut E H) (hy : Point E H Y) (r : Row E H Y) :
    St R E Y →ₗ[R] St R H (next H Y r.val) where
  toFun f := ⟨shortRead E H f.val r.val,row_cycle h hy (mem_top.mp f.property) r⟩
  map_add' _ _ := Subtype.ext (funext fun a => by by_cases hp : Point E H r.val ∧ Relative.Inside H a <;> simp [shortRead,hp])
  map_smul' _ _ := Subtype.ext (funext fun a => by by_cases hp : Point E H r.val ∧ Relative.Inside H a <;> simp [shortRead,hp])

theorem row_at (h : Cut E H) (hy : Point E H Y)
    (r : Row E H Y) (f : St R E Y) (ha : Relative.Inside H a) :
    (row R h hy r f).val a = f.val (r.val :: raiseBy r.val a) :=
  by change shortRead E H f.val r.val a = _; exact ite_eq_left ⟨r.property.1,ha⟩

end
end CommutingLifts.LieVertices.AffineRegular
