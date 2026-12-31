module

public import CommutingLifts.LieVerticesHigherPowers

/-!
# Module profiles and reduction of the free invariants
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

theorem killed_reduction (p : R) (x : Reduction p A) : p • x = 0 := by
  obtain ⟨v,rfl⟩ := quotient_onto p x
  rw [← map_smul]
  exact (Adjacent.red_zero p (box R A) _).mpr ⟨v,rfl⟩

theorem killed_blocks {p q : R} (h : q ∣ p) {m n : ℕ} (x : Powers.Blocks p q m n) :
    p • x = 0 := by
  refine Prod.ext (funext fun i => killed_reduction p (x.1 i)) ?_
  funext i
  change p • x.2 i = 0
  obtain ⟨t,ht⟩ := h
  conv_lhs => lhs; rw [ht,mul_comm]
  rw [mul_smul,killed_reduction,smul_zero]

def reduceMap (p : R) (f : A →ₗ[R] M) : Reduction p A →ₗ[R] Reduction p M :=
  Adjacent.reduce p (X := box R A) (Y := box R M) f

def reduceEquiv (p : R) (e : A ≃ₗ[R] M) : Reduction p A ≃ₗ[R] Reduction p M where
  toLinearMap := reduceMap p e.toLinearMap
  invFun := reduceMap p e.symm.toLinearMap
  left_inv x := by
    obtain ⟨v,rfl⟩ := quotient_onto p x
    exact congrArg (quotientMap (A := A) p) (e.symm_apply_apply v)
  right_inv x := by
    obtain ⟨v,rfl⟩ := quotient_onto p x
    exact congrArg (quotientMap (A := M) p) (e.apply_symm_apply v)

/-- The sequences f,g start at degree ONE. Degree zero is the free rank k. -/
structure Profile (ρ : Rep R G A) (p q : R) (k : ℕ) (f g : ℕ → ℕ) where
  zero : GroupH ρ 0 ≃ₗ[R] (Fin k → R)
  positive : ∀ n, GroupH ρ (n+1) ≃ₗ[R] Powers.Blocks p q (f n) (g n)

namespace Profile

variable {ρ : Rep R G A} {p q : R} {k : ℕ} {f g : ℕ → ℕ} (h : Profile ρ p q k f g)

include h in
theorem killed (hd : q ∣ p) (n : ℕ) (x : GroupH ρ (n+1)) : p • x = 0 := by
  apply (h.positive n).injective
  rw [map_smul,killed_blocks hd,map_zero]

def zeroMod :
    Reduction p (GroupH ρ 0) ≃ₗ[R] Powers.Blocks p q k 0 :=
  (reduceEquiv p h.zero).trans
    ((splitQuotient p (Fin k)).trans LinearEquiv.prodUnique.symm)

end Profile

end
end CommutingLifts.LieVertices.Higher
