module
public import CommutingLifts.LieVerticesBooleanCount
public import CommutingLifts.LieVerticesActualFlags

/-!
# Stable Boolean flags are the flags on the orbit set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction MulAction
namespace Flags.Boolean
open Symmetry Partition

variable {X G : Type} [Group G] [MulAction G X]

def translation (g : G) : Set X ≃o Set X where
  toFun A := (fun i => g⁻¹ • i) ⁻¹' A
  invFun A := (fun i => g • i) ⁻¹' A
  left_inv A := by ext; simp
  right_inv A := by ext; simp
  map_rel_iff' := by
    intro A B
    change ((fun i => g⁻¹ • i) ⁻¹' A ⊆ (fun i => g⁻¹ • i) ⁻¹' B) ↔ A ⊆ B
    constructor
    · intro h i hi
      have e : g⁻¹ • (g • i) ∈ B := h (show g⁻¹ • (g • i) ∈ A by simpa)
      simpa using e
    · exact fun h _ hi => h hi

scoped instance symmetry : Symmetry G (Set X) where
  relabel := translation
  identity A := by ext; simp [translation]
  product g h A := by ext; simp [translation,mul_smul]

variable (P : Subgroup G)

def groupSubset (A : Set (Index P X)) : stable P (Set X) :=
  ⟨label P ⁻¹' A,by
    intro g
    ext i
    change label P ((g⁻¹ : P) • i) ∈ A ↔ label P i ∈ A
    rw [label_move]⟩

theorem constant (A : stable P (Set X)) (g : P) (i : X) :
    g • i ∈ A.val ↔ i ∈ A.val := by
  have h := A.property g⁻¹
  have e := congrArg (fun s : Set X => i ∈ s) h
  change ((g.val⁻¹)⁻¹ • i ∈ A.val) = (i ∈ A.val) at e
  rw [inv_inv] at e
  exact iff_of_eq e

def quotient : Set (Index P X) ≃o stable P (Set X) where
  toFun := groupSubset P
  invFun A := label P '' A.val
  left_inv A := Set.image_preimage_eq A (fun i => Quotient.exists_rep i)
  right_inv A := by
    apply Subtype.ext
    ext i
    change (∃ j ∈ A.val, label P j = label P i) ↔ i ∈ A.val
    refine ⟨?_,fun hi => ⟨i,hi,rfl⟩⟩
    rintro ⟨j,hj,he⟩
    obtain ⟨g,rfl⟩ := (label_iff j i).mp he
    exact (constant P A g i).mp hj
  map_rel_iff' := by
    intro A B
    constructor
    · intro h i hi
      obtain ⟨j,rfl⟩ := Quotient.exists_rep i
      exact h (show j ∈ (groupSubset P A).val from hi)
    · intro h i hi
      exact h hi

variable [Fintype X]

theorem top :
    ∃ a : Rule (⊥ : stable P (Set X)) ⊤, a.Single (Nat.card (Index P X) : ℤ) := by
  let e := quotient (X := X) P
  obtain ⟨a,ha,_⟩ := counted (A := (⊤ : Set (Index P X))) _ (Set.ncard_univ _)
  exact ⟨_,Send.single e.toOrderEmbedding e.map_bot e.map_top
    (fun y _ _ => e.surjective y) a ha⟩

end Flags.Boolean

end LieVertices

end
end CommutingLifts
