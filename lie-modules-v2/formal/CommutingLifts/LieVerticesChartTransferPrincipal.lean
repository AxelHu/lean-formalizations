module

public import CommutingLifts.LieVerticesChartTransferLocalized

/-!
# The cyclic modules as quotients by explicit principal ideals
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open Cohomology Adjacent

variable {S : Type} [CommRing S]

/-- The cyclic module of the cochain calculation is the ordinary quotient
by the principal ideal, even for nonunit and ramified parameters. -/
def principal (q : S) : Reduction q S ≃ₗ[S] S ⧸ Ideal.span {q} := by
  have e : multiples q (box S S) = (Ideal.span {q} : Ideal S) := by
    apply Submodule.ext
    intro x
    rw [Ideal.mem_span_singleton]
    change (∃ y : S, q * y = x) ↔ q ∣ x
    exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩,fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩
  exact Submodule.quotEquivOfEq _ _ e

def principalCopies (q : S) (d : ℕ) :
    (Fin d → Reduction q S) ≃ₗ[S] (Fin d → S ⧸ Ideal.span {q}) :=
  LinearEquiv.piCongrRight fun _ => principal q

variable {W : Type} [AddCommGroup W] [Module S W]

theorem prime_only {r : S} (h : HasFactors r r W) :
    ∃ d : ℕ, Nonempty (W ≃ₗ[S] (Fin d → S ⧸ Ideal.span {r})) := by
  obtain ⟨a,b,⟨e⟩⟩ := h
  exact ⟨a+b,⟨(e.trans (Powers.plus S (Reduction r S) a b)).trans
    (principalCopies r (a+b))⟩⟩

end
end CommutingLifts.LieVertices.ChartTransfer
