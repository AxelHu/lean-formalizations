module
public import CommutingLifts.LieVerticesCountingShift

/-!
# The free-action recurrence for a regular wreath product
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Blocks

variable {p b : ℕ} [hp : Fact p.Prime]

theorem trivial_count (p b : ℕ) [Fact p.Prime] (G X : Type) [Group G] [Fintype G]
    [MulAction G X] :
    Nat.card (Fibre G X (1 : Coordinates p b →* Cycle p)) =
      actionCount p b G X ^ p := by
  rw [Nat.card_congr (trivialEquiv (Coordinates p b) (Cycle p) G X).symm,
    Nat.card_fun,cycle_card]
  rfl

theorem nontrivial_count (G X : Type) [Group G] [Fintype G] [MulAction G X]
    {t : Coordinates p (b+1) →* Cycle p} (ht : t ≠ 1) :
    Nat.card (Fibre G X t) = Nat.card G ^ (p-1) * actionCount p b G X := by
  obtain ⟨e⟩ := shift_kernel ht
  rw [transitive_count G X (shift_onto ht), cycle_card,
    Nat.card_congr (reparametrize (G := G) (X := X) e)]
  rfl

/-- Both summands count homomorphisms, without identifying their images. -/
theorem wreath (p b : ℕ) [Fact p.Prime] (G X : Type) [Group G] [Fintype G]
    [MulAction G X] :
    actionCount p (b+1) (Blocks (Cycle p) G) (Cycle p × X) =
      actionCount p (b+1) G X ^ p +
      (p^(b+1)-1) * Nat.card G ^ (p-1) * actionCount p b G X := by
  let E := Coordinates p (b+1)
  let C := Cycle p
  let := maps_finite E (Blocks C G) (C × X)
  let : Finite (E →* C) := Finite.of_injective (fun f : E →* C => (f : E → C))
    (fun _ _ h => MonoidHom.ext (congrFun h))
  let := Fintype.ofFinite (E →* C)
  have hs : Nat.card (Maps E (Blocks C G) (C × X)) =
      ∑ t : E →* C, Nat.card (Fibre G X t) :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv (project (C := C) (E := E)
      (G := G) (X := X))).symm).trans Nat.card_sigma
  have hu (t : E →* C) (ht : t ∈ (univ : Finset (E →* C)).erase 1) :
      Nat.card (Fibre G X t) = Nat.card G ^ (p-1) * actionCount p b G X :=
    nontrivial_count G X (mem_erase.mp ht).1
  change Nat.card (Maps E (Blocks C G) (C × X)) = _
  have hc : Fintype.card (E →* C) = p^(b+1) :=
    Nat.card_eq_fintype_card.symm.trans (shift_count _ _)
  have h₁ : Nat.card (Fibre G X (1 : E →* C)) = actionCount p (b+1) G X ^ p :=
    trivial_count p (b+1) G X
  rw [hs,← add_sum_erase _ _ (mem_univ (1 : E →* C)), h₁, sum_congr rfl hu,
    sum_const, smul_eq_mul,card_erase_of_mem (mem_univ _), card_univ,hc,mul_assoc]

end
end CommutingLifts.LieVertices.Counting
