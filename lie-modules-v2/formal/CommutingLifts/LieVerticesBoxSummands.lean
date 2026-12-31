module
public import CommutingLifts.LieVerticesBoxArrow

/-!
# The mixed full-vertex criterion on actual module retracts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Box.System
variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
  [Fintype X] [Fintype Y] (a : System G K X) (b : System G K Y)
  [DecidableEq X] [DecidableEq Y]

def injectLeft : Arrow a (a.sum b) where
  f :=
    { toFun := fun x => Sum.elim x 0
      map_add' := by intros; funext i; cases i <;> simp
      map_smul' := by intros; funext i; cases i <;> simp }
  comm x := by
    change blocks a.d b.d *ᵥ Sum.elim x 0 = Sum.elim (a.d *ᵥ x) 0
    rw [blocks,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
    change Sum.elim (a.d *ᵥ x) (b.d *ᵥ 0) = _
    rw [mulVec_zero]
  natural g x := by funext i; cases i <;> rfl

def injectRight : Arrow b (a.sum b) where
  f :=
    { toFun := fun x => Sum.elim (0 : X → K) x
      map_add' := by intros; funext i; cases i <;> simp
      map_smul' := by intros; funext i; cases i <;> simp }
  comm x := by
    change blocks a.d b.d *ᵥ Sum.elim (0 : X → K) x = Sum.elim (0 : X → K) (b.d *ᵥ x)
    rw [blocks,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
    change Sum.elim (a.d *ᵥ 0) (b.d *ᵥ x) = _
    rw [mulVec_zero]
  natural g x := by funext i; cases i <;> rfl

def projectLeft : Arrow (a.sum b) a where
  f :=
    { toFun := fun x => x ∘ Sum.inl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  comm x := by
    change a.d *ᵥ (x ∘ Sum.inl) = (blocks a.d b.d *ᵥ x) ∘ Sum.inl
    rw [blocks,fromBlocks_mulVec,zero_mulVec,add_zero]
    rfl
  natural _ _ := rfl

def projectRight : Arrow (a.sum b) b where
  f :=
    { toFun := fun x => x ∘ Sum.inr
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  comm x := by
    change b.d *ᵥ (x ∘ Sum.inr) = (blocks a.d b.d *ᵥ x) ∘ Sum.inr
    rw [blocks,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add]
    rfl
  natural _ _ := rfl

theorem summands :
    Nonempty (Retract (MonoidAlgebra K G) (a.sum b).space a.space) ∧
    Nonempty (Retract (MonoidAlgebra K G) (a.sum b).space b.space) :=
  ⟨(a.injectLeft b).pair (a.projectLeft b) (fun _ => rfl),
    (a.injectRight b).pair (a.projectRight b) (fun _ => rfl)⟩

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (gp : IsPGroup p G)

include gp in
theorem common {U V : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    (h : ∀ Q, ∃ n, a.At Q n ∧ b.At Q n)
    (s : Retract (MonoidAlgebra K G) a.space U)
    (t : Retract (MonoidAlgebra K G) b.space V)
    (hu : Indecomposable (MonoidAlgebra K G) U) (hv : Indecomposable (MonoidAlgebra K G) V)
    (hs : Vertex K (⊤ : Subgroup G) U) (ht : Vertex K (⊤ : Subgroup G) V) :
    Nonempty (U ≃ₗ[MonoidAlgebra K G] V) := by
  obtain ⟨c⟩ := a.mixed b (gp.to_subgroup ⊤) (fun Q _ => h Q)
  obtain ⟨⟨l⟩,⟨r⟩⟩ := a.summands b
  exact common_cap c.iso (l.comp s) (r.comp t) hu hv hs ht

end Box.System

end LieVertices

end
end CommutingLifts
