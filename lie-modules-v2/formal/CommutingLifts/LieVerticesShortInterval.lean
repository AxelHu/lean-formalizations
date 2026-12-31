module
public import CommutingLifts.LieVerticesLatticeModels
public import Mathlib.Order.Setoid.Basic

/-!
# The first two relative flag complexes and the finite partition lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [PartialOrder D] {l r : D}

/-- No element strictly separates the endpoints. The equal-endpoint case is allowed. -/
def Short (l r : D) : Prop := ∀ i : D, l ≤ i → i ≤ r → i = l ∨ i = r

namespace Short

variable (h : Short l r)

include h in
theorem all (x : Chain l r) : x.val = {l,r} := by
  ext i
  rw [mem_insert,mem_singleton]
  constructor
  · exact fun hi => (x.property.within i hi).elim (h i)
  · rintro (rfl|rfl)
    · exact x.property.first
    · exact x.property.last

def rule (h : Short l r) : Rule l r where
  key _ := 0
  point _ := none
  monotone _ _ _ := le_rfl
  same x y _ _ := ⟨rfl,fun _ => Subtype.ext ((h.all x).trans (h.all y).symm)⟩
  toggle _ _ he := by cases he

theorem singleton (i : D) : Short i i :=
  fun _ a b => Or.inl (le_antisymm b a)

theorem zero (i : D) : (singleton i).rule.Single 0 := by
  intro x _
  simp [rank,(singleton i).all x]

theorem one (hne : l ≠ r) : h.rule.Single 1 := by
  intro x _
  simp [rank,h.all x,hne]

omit h in
def pair (le : l ≤ r) : Chain l r :=
  ⟨{l,r},by
    refine ⟨by simp,by simp,?_,?_⟩
    · simp only [mem_insert,mem_singleton]
      rintro _ (rfl|rfl) <;> simp [le]
    · simp only [mem_insert,mem_singleton]
      rintro _ (rfl|rfl) _ (rfl|rfl) <;> simp [le]⟩

theorem count [Fintype D] (le : l ≤ r) : Fintype.card h.rule.cells = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨⟨h.pair le,rfl⟩,fun x => Subtype.ext (Subtype.ext (h.all x.val))⟩

end Short

namespace Partition

variable {X : Type}

scoped instance finite [Fintype X] : Fintype (Setoid X) :=
  Fintype.ofInjective (fun r => fun x y => r x y)
    (fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))

def Spine (a : X) (s : Setoid X) := ∀ i j, s i j → s a i ∨ i = j

def Comb (a : X) (x : Full (Setoid X)) := ∀ i ∈ x.val, Spine a i

end Partition
end Flags

end LieVertices

end
end CommutingLifts
