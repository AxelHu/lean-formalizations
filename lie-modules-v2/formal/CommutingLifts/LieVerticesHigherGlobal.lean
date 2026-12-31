module

public import CommutingLifts.LieVerticesHigherChart

/-!
# Square-free exponent and finiteness in positive degrees
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

variable [Fintype G] (ρ : Rep R G A) (m : ℕ)

/-- Each maximal ideal above an order prime is tested on the corresponding
local coefficient representation. -/
def Charts : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ∀ Q : Ideal R, ∀ [Q.IsMaximal],
    (p : R) ∈ Q → Chart Q.primeCompl ρ p m

variable (h : Charts ρ m)

include h in
theorem radical_killed (n : ℕ) (x : GroupH ρ (n+1)) :
    (∏ p ∈ (Fintype.card G).primeFactors, p) • x = 0 := by
  apply Localize.radical_zero R Fintype.card_ne_zero x (order_killed ρ n x)
  intro p hp hd Q hQ hq
  obtain ⟨s,hs⟩ := (h p hp hd Q hq).killed hp n x
  exact ⟨s.val,Ideal.mem_primeCompl_iff.mp s.property,hs⟩

include h in
theorem squarefree_exponent (n : ℕ) : Squarefree (AddMonoid.exponent (GroupH ρ (n+1))) :=
  Squarefree.squarefree_of_dvd
    (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (radical_killed ρ m h n))
    (Nat.squarefree_prod_primeFactors _)

include h in
theorem torsion [Module.Finite ℤ A] (n : ℕ) :
    Finite (GroupH ρ (n+1)) ∧ Squarefree (AddMonoid.exponent (GroupH ρ (n+1))) :=
  ⟨finite_positive ρ n,squarefree_exponent ρ m h n⟩

end
end CommutingLifts.LieVertices.Higher
