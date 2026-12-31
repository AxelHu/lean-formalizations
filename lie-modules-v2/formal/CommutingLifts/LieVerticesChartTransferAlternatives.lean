module

public import CommutingLifts.LieVerticesChartTransferPrincipal

/-!
# Explicit cyclic factor alternatives, including the case p = 2
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

variable {S W : Type} [CommRing S] [IsDomain S] [AddCommGroup W] [Module S W]
    {p m : ℕ} [Fact p.Prime]

/-- The second kind of factor can occur only at odd primes dividing the
monomial exponent. The prime two is merged with the first kind. -/
theorem alternatives (h : HasFactors (p : S) (Character.extra S (PrimeLine.s p) m) W) :
    (∃ d : ℕ, Nonempty (W ≃ₗ[S] (Fin d → S ⧸ Ideal.span {(p : S)}))) ∨
      (p ∣ m ∧ p ≠ 2 ∧ ∃ u : Sˣ, orderOf u = p ∧ ∃ d e : ℕ, 0 < e ∧
        Nonempty (W ≃ₗ[S] (Fin d → S ⧸ Ideal.span {(p : S)}) ×
          (Fin e → S ⧸ Ideal.span {1 - (u : S)}))) := by
  have hp : (Fintype.card (PrimeLine.B p)).Prime := by rw [PrimeLine.card]; exact Fact.out
  have he := Character.extra_kind (R := S) (PrimeLine.s p) m hp
  rw [PrimeLine.card] at he
  rcases he with he | ⟨hd,u,hu,he⟩
  · rw [he] at h
    exact Or.inl (prime_only h)
  rw [he] at h
  by_cases h₂ : p = 2
  · have hs : (u : S)^2 = 1 := by
      rw [← Units.val_pow_eq_pow_val,← h₂,← hu,pow_orderOf_eq_one,Units.val_one]
    have hn : (u : S) ≠ 1 := by
      intro he
      exact (Fact.out : p.Prime).ne_one (hu.symm.trans (orderOf_eq_one_iff.mpr (Units.ext he)))
    have hq : 1 - (u : S) = (p : S) := by
      rw [(sq_eq_one_iff.mp hs).resolve_left hn,h₂,Nat.cast_ofNat,
        sub_neg_eq_add,one_add_one_eq_two]
    rw [hq] at h
    exact Or.inl (prime_only h)
  obtain ⟨d,e,⟨a⟩⟩ := h
  by_cases hz : e = 0
  · subst e
    exact Or.inl ⟨d,⟨(a.trans LinearEquiv.prodUnique).trans (principalCopies (p : S) d)⟩⟩
  exact Or.inr ⟨hd,h₂,u,hu,d,e,Nat.pos_of_ne_zero hz,
    ⟨a.trans (LinearEquiv.prodCongr
      (principalCopies (p : S) d) (principalCopies (1-(u : S)) e))⟩⟩

end
end CommutingLifts.LieVertices.ChartTransfer
