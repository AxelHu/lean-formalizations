module
public import CommutingLifts.LieVerticesCountingRecurrence

/-!
# Independent actions of disjoint factors on the union of their letter sets
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

namespace ProductAction

variable {I : Type} {G X : I → Type} [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)]

@[instance_reducible] def action (G X : I → Type) [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)] :
    MulAction (∀ i, G i) (Σ i, X i) where
  smul g z := ⟨z.1,g z.1 • z.2⟩
  one_smul := by rintro ⟨i,x⟩; exact congrArg (Sigma.mk i) (one_smul (G i) x)
  mul_smul := by
    rintro g h ⟨i,x⟩
    exact congrArg (Sigma.mk i) (mul_smul (g i) (h i) x)

attribute [local instance] action

theorem faithful [∀ i, FaithfulSMul (G i) (X i)] :
    FaithfulSMul (∀ i, G i) (Σ i, X i) := by
  constructor
  intro g h he
  funext i
  apply eq_of_smul_eq_smul (α := X i)
  intro x
  exact (Sigma.mk.inj_iff.mp (show (⟨i,g i • x⟩ : Σ i, X i) = ⟨i,h i • x⟩
    from he ⟨i,x⟩)).2 |> eq_of_heq

def split (E : Type) [Group E] (G X : I → Type)
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)] :
    Maps E (∀ i, G i) (Σ i, X i) ≃ (∀ i, Maps E (G i) (X i)) where
  toFun f i := ⟨MonoidHom.mk' (fun u => f.val u i)
    (fun u v => congrFun (map_mul f.val u v) i),
    fun u x h => f.property u ⟨i,x⟩ (congrArg (Sigma.mk i) h)⟩
  invFun a := ⟨MonoidHom.mk' (fun u i => (a i).val u)
    (fun u v => funext fun i => map_mul (a i).val u v),by
      rintro u ⟨i,x⟩ h
      apply (a i).property u x
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [∀ i, Fintype (G i)] [∀ i, Finite (X i)]
    [∀ i, FaithfulSMul (G i) (X i)]

theorem sylow_product {n p : ℕ} [hp : Fact p.Prime]
    (hx : (∑ i, Nat.card (X i)) = n)
    (hg : (∏ i, Nat.card (G i)) = p ^ n.factorial.factorization p)
    (P : Sylow p (Sn n)) (b : ℕ) :
    actionCount p b P (Letter n) = ∏ i, actionCount p b (G i) (X i) := by
  have hx' : Nat.card (Σ i, X i) = n := Nat.card_sigma.trans hx
  have hg' : Nat.card (∀ i, G i) = p ^ n.factorial.factorization p := Nat.card_pi.trans hg
  let := faithful (G := G) (X := X)
  rw [← sylow_transfer hx' hg' P b]
  exact (Nat.card_congr (split (Coordinates p b) G X)).trans Nat.card_pi

end ProductAction

end
end CommutingLifts.LieVertices.Counting
