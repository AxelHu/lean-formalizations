module

public import CommutingLifts.LieVerticesHigherTensorRecursion

/-!
# The derived isomorphism on the literal tensor products of the line sequence
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line.TensorSequence

open Tensor TensorProduct

variable {R G B I A L : Type} [CommRing R] [Group G] [CommGroup B] [Fintype B] [Fintype I]
    [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
    {u : Option I → G →* B} {ρ : Rep R G A} {κ : Rep R (G × B) L}
    (e : TensorSequence u ρ κ)

omit [Fintype B] in
theorem descends (χ : G × B →* Rˣ) (hc : ∀ b, χ (1,b) = 1) :
    (χ.comp (MonoidHom.inl G B)).comp (MonoidHom.fst G B) = χ := by
  apply MonoidHom.ext
  rintro ⟨g,b⟩
  change χ (g,1) = χ (g,b)
  calc χ (g,1)
      _ = χ (g,1) * χ (1,b) := by rw [hc,mul_one]
      _ = χ (g,b) := by rw [← map_mul]; simp

theorem line_regular {p : R} (hp : IsSMulRegular A p) :
    IsSMulRegular (A ⊗[R] R) p := by
  intro x y h
  apply (TensorProduct.rid R A).injective
  apply hp
  change p • (TensorProduct.rid R A) x = p • (TensorProduct.rid R A) y
  rw [← map_smul,← map_smul]
  exact congrArg (TensorProduct.rid R A) h

/-- The short exact sequence in this statement is entirely untwisted.
The left and right tensor factors use the given character and its descent. -/
def derived (s : B) (hs : Generates s) (hp : IsSMulRegular A (Fintype.card B : R))
    (χ : G × B →* Rˣ) (hc : ∀ b, χ (1,b) = 1) (n : ℕ) :
    GroupH (κ.tprod (Character.line χ)) n ≃ₗ[R]
      (I → GroupH (ρ.tprod (Character.line (χ.comp (MonoidHom.inl G B)))) n) ×
      Slot.Family (groups (reduced (Fintype.card B : R)
        (ρ.tprod (Character.line (χ.comp (MonoidHom.inl G B)))))) 2 (n+1) := by
  have a := (e.twist (χ.comp (MonoidHom.inl G B))).derived s hs (line_regular hp) n
  rw [descends χ hc] at a
  exact a

def derivedMod (s : B) (hs : Generates s) (hp : (Fintype.card B : R) = 0) (n : ℕ) :
    GroupH κ n ≃ₗ[R] (Option I → GroupH ρ n) × Slot.Family (groups ρ) 1 n :=
  e.sequence.derivedMod s hs hp n

end Line.TensorSequence

end
end CommutingLifts.LieVertices.Higher
