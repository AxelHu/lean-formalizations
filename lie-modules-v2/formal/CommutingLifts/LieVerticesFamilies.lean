module
public import CommutingLifts.LieVerticesCorners
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Ring.Action.Subobjects
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Transfer as an equivariant family and the ideal of proper traces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]

/-- The ring fixed by the entire acting group. -/
def invariantRing (G A : Type) [Group G] [Ring A] [MulSemiringAction G A] : Subring A where
  carrier := {x | ∀ g : G, g • x = x}
  mul_mem' := by
    intro x y hx hy g
    rw [smul_mul', hx g, hy g]
  add_mem' := by
    intro x y hx hy g
    rw [smul_add, hx g, hy g]
  neg_mem' := by
    intro x hx g
    rw [smul_neg, hx g]
  one_mem' := fun g => smul_one g
  zero_mem' := fun g => smul_zero g

theorem invariant {x : invariantRing G A} (g : G) : g • (x : A) = x := x.property g

def restrict (P : Subgroup G) : invariantRing G A →+* invariantRing P A where
  toFun x := ⟨x.val, fun g => invariant g.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A collection of coefficients indexed by a group set. -/
def Family (G : Type) [Group G] {X : Type} [MulAction G X] [MulSemiringAction G A]
    (f : X → A) : Prop := ∀ (g : G) i, f (g • i) = g • f i

variable {X Y : Type} [MulAction G X] [MulAction G Y]

theorem Family.sum_mem [Fintype X] {f : X → A} (h : Family G f) :
    (∑ i, f i) ∈ invariantRing G A := by
  intro g
  rw [Finset.smul_sum]
  simp only [← h g]
  exact Equiv.sum_comp (toPerm (β := X) g) f

theorem Family.restrict {f : X → A} (h : Family G f) (P : Subgroup G) :
    Family P f := fun g => h g.val

/-- A sum of traces from proper subgroups of P. One can use ambient G-sets:
the P-orbit of the identity coset in G/Q is P/Q. -/
def Small (P : Subgroup G) (x : A) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : MulAction G X) (f : X → A),
    Family P f ∧ (∀ i ∈ fixedPoints P X, f i = 0) ∧ ∑ i, f i = x

variable {P : Subgroup G} {x y : A}

theorem Small.zero [Fintype G] (P : Subgroup G) : Small P (0 : A) := by
  exact ⟨G, inferInstance, inferInstance, fun _ => 0, fun g _ => (smul_zero g).symm,
    fun _ _ => rfl, by simp⟩

theorem Small.add (hx : Small P x) (hy : Small P y) : Small P (x + y) := by
  obtain ⟨X, instX, actX, f, hf, hf0, rfl⟩ := hx
  obtain ⟨Y, instY, actY, g, hg, hg0, rfl⟩ := hy
  refine ⟨X ⊕ Y, inferInstance, inferInstance, Sum.elim f g, ?_, ?_, ?_⟩
  · intro p i
    cases i with
    | inl i => exact hf p i
    | inr i => exact hg p i
  · intro i hi
    cases i with
    | inl i => exact hf0 i fun p => Sum.inl.inj (hi p)
    | inr i => exact hg0 i fun p => Sum.inr.inj (hi p)
  · simp [Fintype.sum_sum_type]

theorem Small.map (hx : Small P x) (u : A →+ A) (h : ∀ (g : P) z, u (g • z) = g • u z) :
    Small P (u x) := by
  obtain ⟨X, instX, actX, f, hf, hf0, rfl⟩ := hx
  refine ⟨X, instX, actX, fun i => u (f i), ?_, ?_, (map_sum u f univ).symm⟩
  · intro g i
    dsimp only
    rw [hf g i, h]
  · intro i hi
    dsimp only
    rw [hf0 i hi, map_zero]

theorem Small.left (hx : Small P x) (z : invariantRing P A) :
    Small P (z.val * x) := by
  apply hx.map (AddMonoidHom.mulLeft z.val)
  intro g w
  change z.val * (g • w) = g • (z.val * w)
  rw [smul_mul', invariant]

theorem Small.right (hx : Small P x) (z : invariantRing P A) :
    Small P (x * z.val) := by
  apply hx.map (AddMonoidHom.mulRight z.val)
  intro g w
  change (g • w) * z.val = g • (w * z.val)
  rw [smul_mul', invariant]

variable [Fintype G]

def properTraces (P : Subgroup G) (A : Type) [Ring A] [MulSemiringAction G A] :
    Ideal (invariantRing P A) where
  carrier := {x | Small P x.val}
  zero_mem' := Small.zero P
  add_mem' hx hy := Small.add hx hy
  smul_mem' z _ hx := Small.left hx z

instance (P : Subgroup G) : (properTraces P A).IsTwoSided where
  mul_mem_of_left z hx := Small.right hx z

abbrev Brauer (P : Subgroup G) (A : Type) [Ring A] [MulSemiringAction G A] :=
  (invariantRing P A) ⧸ properTraces P A

abbrev br (P : Subgroup G) : invariantRing P A →+* Brauer P A :=
  Ideal.Quotient.mk (properTraces P A)

theorem br_zero {u : invariantRing P A} : br P u = 0 ↔ Small P u.val :=
  Ideal.Quotient.eq_zero_iff_mem

end LieVertices

end
end CommutingLifts
