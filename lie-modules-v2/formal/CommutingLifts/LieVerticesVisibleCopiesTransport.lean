module

public import CommutingLifts.LieVerticesGreenVisibility

/-!
# Visibility at the full subgroup after changing the ambient group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Green
noncomputable section

open Actual Finset MulAction Module
open scoped Classical

variable {G A B : Type} [Group G] (P : Subgroup G) [Ring A] [MulSemiringAction G A]
    [Ring B] [MulSemiringAction P B]
    (φ : B ≃+* A) (hφ : ∀ (p : P) b, φ (p • b) = p.val • φ b)

/-- An equivariant ring isomorphism also identifies the two rings of P-invariants. -/
def fixedTransport : invariantRing P B ≃+* invariantRing P A :=
  RingEquiv.ofBijective (sendInvariant φ hφ) (by
    constructor
    · intro x y he
      exact Subtype.ext (φ.injective (congrArg Subtype.val he))
    intro y
    have h : φ.symm y.val ∈ invariantRing P B := by
      intro p
      apply φ.injective
      rw [hφ, φ.apply_symm_apply]
      exact y.property p
    exact ⟨⟨φ.symm y.val, h⟩, Subtype.ext (φ.apply_symm_apply _)⟩)

theorem fixedTransport_val (x : invariantRing P B) :
    (fixedTransport P φ hφ x).val = φ x.val := rfl

include hφ in
/-- The smallness witness restricts to a P-set on which the full subgroup has
the same fixed points. -/
theorem pull_small {b : B} (hb : Small P (φ b)) : Small (⊤ : Subgroup P) b := by
  obtain ⟨X, fX, aX, f, hf, h0, ht⟩ := hb
  refine ⟨X, fX, inferInstance, fun i => φ.symm (f i), ?_, ?_, ?_⟩
  · intro p i
    change φ.symm (f (p.val • i)) = p.val • φ.symm (f i)
    apply φ.injective
    rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply]
    exact hf p.val i
  · intro i hi
    have hfix : i ∈ fixedPoints P X := fun p => hi ⟨p, Subgroup.mem_top _⟩
    exact (congrArg φ.symm (h0 i hfix)).trans (map_zero φ.symm)
  · rw [← map_sum, ht, φ.symm_apply_apply]

variable [Fintype G] [Fintype P]

/-- A full-vertex projector on the restricted module has nonzero ambient Brauer image. -/
theorem br_ne_of_full_vertex {x : invariantRing P B} (hx : IsIdempotentElem x)
    (hv : AtVertex (⊤ : Subgroup P) x) :
    br P (fixedTransport P φ hφ x) ≠ 0 := by
  intro hz
  have hs : Small P (φ x.val) := br_zero.mp hz
  apply hv.nonzero hx
  exact Subtype.ext (br_zero.mpr (pull_small P φ hφ hs))

end
end CommutingLifts.LieVertices.Green
