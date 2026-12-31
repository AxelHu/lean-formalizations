module

public import CommutingLifts.LieVerticesHigherIntegralFirst

/-!
# A first-cohomology basis count for p-group restriction data
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace InducedCopies

variable {G I A : Type} [Group G] [Fintype I] [AddCommGroup A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] {P : I → Subgroup G}
    {ρ : Rep ℤ G A} {σ : ∀ i, Rep ℤ (P i) (N i)} {m a : I → ℕ}
    (D : InducedCopies ρ σ m) (p : ℕ) [Fact p.Prime]
    (h : ∀ i, Listed (PrimeLine.B p) (σ i) (a i))

def first_prime : GroupH ρ 1 ≃ₗ[ℤ] (Fin (∑ i, m i * Series.count p (a i)) → ZMod p) := by
  have hr : (Fintype.card (PrimeLine.B p) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let e := first_iso D h (PrimeLine.s p) (PrimeLine.generates p) hr
  rw [PrimeLine.card] at e
  exact e.trans (LinearEquiv.piCongrRight fun _ => Residue.integer p)

@[instance_reducible] def firstModule : Module (ZMod p) (GroupH ρ 1) :=
  AddCommGroup.zmodModule (fun x => ByRestriction.killed (ByRestriction.ofCopies D h) 0 x)

include D h in
theorem first_dimension :
    letI := firstModule D p h
    finrank (ZMod p) (GroupH ρ 1) = ∑ i, m i * Series.count p (a i) := by
  let := firstModule D p h
  let e := Residue.scalar p (first_prime D p h)
  rw [e.finrank_eq,Module.finrank_pi,Fintype.card_fin]

end InducedCopies

end
end CommutingLifts.LieVertices.Higher
