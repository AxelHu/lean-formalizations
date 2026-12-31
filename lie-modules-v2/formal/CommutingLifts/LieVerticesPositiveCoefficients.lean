module
public import CommutingLifts.LieVerticesPositiveResidue
public import CommutingLifts.LieVerticesLadderModular

/-!
# Positive integral multiplicities in all ranks including zero
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open PowerSeries
namespace RankProfile
open Higher.Series

def contribution (p a : ℕ) : PS :=
  X * (P p a - ((if a = 0 then 1 else 0 : ℕ) : PS)) * (1 + X)⁻¹

/-- Degree n+1. The integer numerator recovers the coefficient by law_at. -/
def copies (p a n : ℕ) : ℕ := (coeff (n+1) (contribution p a)).num.natAbs

omit [Fact p.Prime] in
theorem zero (p : ℕ) : contribution p 0 = 0 := by
  simp only [contribution,P_zero,ite_true,Nat.cast_one,sub_self,mul_zero,zero_mul]

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {ρ : Rep R G A} {a : ℕ} {q : R} (l : Plain ρ p a q)

omit [Fact p.Prime] in
include l in
theorem law_at : contribution p a = positive l.f ∧ positive l.g = 0 := by
  refine ⟨l.series.1.symm,?_⟩
  rw [l.series.2,mul_zero,zero_mul]

omit [Fact p.Prime] in
theorem amounts (s : ℕ) : copies p a s = l.f s := by
  rw [copies,(law_at l).1,read_positive]
  simp

omit [Fact p.Prime] in
include l in
theorem coefficient (s : ℕ) :
    coeff (s+1) (contribution p a) = (copies p a s : ℚ) := by
  rw [amounts l,(law_at l).1,read_positive]

omit [Fact p.Prime] in
theorem remaining (s : ℕ) : l.g s = 0 := by
  have he := read_positive l.g s
  rw [(law_at l).2,map_zero] at he
  exact_mod_cast he.symm

def law_iso (s : ℕ) (l : Plain ρ p a q) :
    GroupH ρ (s+1) ≃ₗ[R] (Fin (copies p a s) → Reduction (p : R) R) :=
  (l.profile.positive s).trans
    ((Powers.adjust _ _ (amounts l s).symm (remaining l s)).trans LinearEquiv.prodUnique)

omit [Fact p.Prime] in
include l in
theorem initial : copies p a 0 = count p a := by
  cases a with
  | zero => simp [copies,zero,count]
  | succ b => exact (amounts l 0).trans (first_count l)

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
