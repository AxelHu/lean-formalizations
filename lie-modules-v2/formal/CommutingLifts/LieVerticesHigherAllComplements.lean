module

public import CommutingLifts.LieVerticesHigherComplementCount

/-!
# A layer indexed by all linear complements has the required size
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

namespace Ladder

variable {a : ℕ} {ρ : Rep R G A} (d : Ladder R B ρ a)

open Line

include d in
theorem order : Nat.card G = Fintype.card B^(a+1) := by
  induction d with
  | line => rw [pow_one,Nat.card_eq_fintype_card]
  | change t e h => exact (Nat.card_congr e.φ.toEquiv).symm.trans h
  | extend t e hi hc h =>
    rw [Nat.card_prod,h,Nat.card_eq_fintype_card,pow_succ _ (_+1)]

variable (s : B) (hs : Generates s)

include d hs in
theorem dual_count : Nat.card (G →* B) = Fintype.card B^(a+1) := by
  induction d with
  | line => rw [Nat.card_congr (dualLine s hs),Nat.card_eq_fintype_card,pow_one]
  | change t e h => exact (Nat.card_congr (dualMove e.φ)).trans h
  | extend t e hi hc h =>
    rw [Nat.card_congr dualProd,Nat.card_prod,h,Nat.card_congr (dualLine s hs),
      Nat.card_eq_fintype_card,pow_succ _ (_+1)]

include d hs in
theorem complement_count : Nat.card (Complements G B) = Nat.card G := by
  rw [← Nat.card_congr (enumerate (G := G) (B := B)),d.dual_count s hs,d.order]

/-- For a full enumeration of the linear complements no input about
their number is required. -/
def all {I L : Type} [Fintype I] [AddCommGroup L] [Module R L]
    {κ : Rep R (G × B) L}
    (u : Option I ≃ (G →* B)) (e : Line.Sequence u ρ κ) (hc : Covariant κ) :
    Ladder R B κ (a+1) := by
  have hi := (Nat.card_congr u).trans (d.dual_count s hs)
  rw [Nat.card_eq_fintype_card,Fintype.card_option] at hi
  exact d.extend e hi hc

end Ladder

end
end CommutingLifts.LieVertices.Higher
