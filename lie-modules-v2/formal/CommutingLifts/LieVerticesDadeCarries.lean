module
public import CommutingLifts.LieVerticesDadeRepresentation

/-!
# A tensor certificate with exactly one fixed basis vector at the whole group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open scoped TensorProduct


namespace Space

variable {a b : Space G K} {s t : Subgroup G → ℤ}

/-- An explicit permuted complex with one cell fixed by the full group. -/
def Witness (a : Space G K) (s : Subgroup G → ℤ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : MulAction G X)
    (c : Box.System G K X), a.Models c ∧
      (∀ P, c.At P (s P)) ∧ Nat.card (fixedPoints (⊤ : Subgroup G) X) = 1

theorem Witness.same (h : a.Witness s) (he : ∀ P, s P = t P) : a.Witness t :=
  funext he ▸ h

theorem Witness.shift (h : a.Witness s) (k : ℤ) :
    a.Witness (fun P => s P + k) := by
  obtain ⟨X,fi,de,act,c,m,u,v⟩ := h
  exact ⟨X,fi,de,act,c.adjust k,m,fun P => c.at_adjust P (u P) k,v⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p] (gp : IsPGroup p G)

include gp in
theorem Witness.product (ha : a.Witness s) (hb : b.Witness t) :
    (a.tensor b).Witness (fun P => s P + t P) := by
  obtain ⟨X,fi,de,act,c,m,u,v⟩ := ha
  obtain ⟨Y,fj,dy,ay,d,l,w,z⟩ := hb
  refine ⟨X × Y,inferInstance,inferInstance,inferInstance,c.prod d,
    m.product l (u ⊥) (w ⊥),fun P => c.at_prod d (gp.to_subgroup P) (u P) (w P),?_⟩
  rw [← Nat.card_congr (Box.pair (⊤ : Subgroup G) (X := X) (Y := Y)),
    Nat.card_prod,v,z,one_mul]

end Space
end Dade

end LieVertices

end
end CommutingLifts
