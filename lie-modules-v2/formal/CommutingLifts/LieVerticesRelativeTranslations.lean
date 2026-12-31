module
public import CommutingLifts.LieVerticesRelativeSlice

/-!
# Norm and fixed rows for an additive action by flag permutations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : P} {G : Type} [AddCommGroup G]

structure Translations (G : Type) [AddCommGroup G] (E D : P) where
  move : G → Motion E D
  zero (x : P) : (move 0).perm x = x
  add (u v : G) (x : P) : (move (u+v)).perm x = (move v).perm ((move u).perm x)

namespace Translations

variable (m : Translations G E D)

def send (u : G) (a : List P) := a.map (m.move u).perm

@[simp] theorem send_zero (a : List P) : m.send 0 a = a :=
  map_fixed fun x _ => m.zero x

theorem send_add (u v : G) (a : List P) : m.send (u+v) a = m.send v (m.send u a) := by
  rw [send,send,send,List.map_map]
  exact List.map_congr_left fun x _ => m.add u v x

theorem send_chamber (u : G) (a : List P) : Chamber E D (m.send u a) ↔ Chamber E D a :=
  (m.move u).chamber a

variable {A : Type} [AddCommGroup A]

def Constant (f : List P → A) : Prop := ∀ (u : G) (a : List P), f (m.send u a) = f a

variable [Fintype P] {R : Type} [CommRing R] [Module R A]

def fixed (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    Submodule R (top R A E D) where
  carrier := {f | m.Constant f.val}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} hf hg u a => congrArg₂ (· + ·) (hf u a) (hg u a)
  smul_mem' := fun r _ hf u a => congrArg (r • ·) (hf u a)

theorem fixed_iff {f : top R A E D} : f ∈ m.fixed R A ↔
    ∀ u, (m.move u).pull R A f = f := by
  constructor
  · intro hf u
    exact Subtype.ext (funext (hf u))
  · intro h u a
    exact congrArg (fun z : top R A E D => z.val a) (h u)

variable [Fintype G]

def norm (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    top R A E D →ₗ[R] top R A E D :=
  ∑ u, ((m.move u).pull R A).toLinearMap

theorem norm_apply (f : top R A E D) (a : List P) :
    (m.norm R A f).val a = ∑ u, f.val (m.send u a) := by
  rw [norm,LinearMap.sum_apply,Submodule.coe_sum]
  exact Finset.sum_apply _ _ _

theorem norm_constant (f : top R A E D) : m.norm R A f ∈ m.fixed R A := by
  intro u a
  rw [m.norm_apply,m.norm_apply]
  simp_rw [← m.send_add]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun v => f.val (m.send v a))

def stabilizing (H x : P) := univ.filter (fun u : G => (m.move u).perm x ≤ H)

/-- Fibres are tested only on single subspaces. The panel equations and
the norm and fixed-space statements are consequences. -/
structure Fibres (H : P) (p : ℕ) : Prop where
  full (x : P) : x ≤ E → x ⊓ D = ⊥ → dim D + dim x = dim E →
    ∃! u : G, (m.move u).perm x ≤ H
  prior (x : P) : x ≤ H → x ⊓ D = ⊥ → dim D + dim x + 1 = dim E →
    (m.stabilizing H x).card = p
  fixes (x : P) : x ≤ H → ∀ u ∈ m.stabilizing H x, ∀ y ≤ x, (m.move u).perm y = y

end Translations

end
end CommutingLifts.LieVertices.Relative
