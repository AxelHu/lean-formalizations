module

public import CommutingLifts.LieVerticesHigherTransporters

/-!
# Direct product of cohomology on the orbit stabilizers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {X : Type} [MulAction G X]

open MulAction Norms

namespace Fibres

variable {ρ : Rep R G M} {σ : (x : X) → Rep R (stabilizer G x) A}
    (S : Fibres ρ σ)

def components : Components ρ (fun i : Orbits G X => act (σ i.out)) where
  e := LinearEquiv.ofBijective S.assemble ⟨S.injective,S.surjective⟩
  move g x i := by
    apply Subtype.ext
    funext t
    change S.e (ρ t (ρ g x)) i.out = S.e (ρ (t*g) x) i.out
    rw [map_mul,mul_apply_eq_comp]

def iso (n : ℕ) : GroupH ρ n ≃ₗ[R] ((i : Orbits G X) → GroupH (σ i.out) n) :=
  (S.components.iso n).trans (LinearEquiv.piCongrRight fun i => Shapiro.iso n (σ i.out))

include S in
theorem factors [Finite X] {p q : R} (n : ℕ) (h : ∀ x, HasFactors p q (GroupH (σ x) n)) :
    HasFactors p q (GroupH ρ n) :=
  (HasFactors.family fun i : Orbits G X => h i.out).ofEquiv (S.iso n)

end Fibres

end
end CommutingLifts.LieVertices.Higher
