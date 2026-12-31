module

public import CommutingLifts.LieVerticesSplitSymTrace
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.LittleWedderburn

/-!
# Density over the Schur division ring of a finite prime-field module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SplitSym
noncomputable section

open Module Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem prime_finite (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] :
    Finite (PrimeAlgebra p I) := by
  apply Finite.of_injective (fun x : PrimeAlgebra p I => (x.coeff : Equiv.Perm I → ZMod p))
  intro u v h
  ext g
  exact congrFun h g

theorem prime_char (p : ℕ) [Fact p.Prime] (I : Type) :
    CharP (PrimeAlgebra p I) p := by
  apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
  rw [← map_natCast (algebraMap (ZMod p) (PrimeAlgebra p I)),ZMod.natCast_self,map_zero]

theorem end_finite (R V : Type) [Ring R] [AddCommGroup V] [Module R V] [Finite V] :
    Finite (End R V) :=
  Finite.of_injective (fun f : End R V => (f : V → V)) DFunLike.coe_injective

theorem end_char (R V : Type) [Ring R] [CharP R p]
    [AddCommGroup V] [Module R V] [IsSimpleModule R V] : CharP (End R V) p := by
  apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
  ext v
  rw [natCast_apply_eq_smul,← Nat.cast_smul_eq_nsmul R,CharP.cast_eq_zero,zero_smul]
  rfl

variable (p : ℕ) [Fact p.Prime] (I V : Type) [Fintype I] [AddCommGroup V]
  [Module (PrimeAlgebra p I) V] [IsSimpleModule (PrimeAlgebra p I) V] [Finite V]

local notation "R" => PrimeAlgebra p I
local notation "E" => End R V

/-- The prime-field group action spans every endomorphism over its commutant.
Taking traces of rank-one matrices forces that commutant to be the prime field. -/
theorem prime_split (f : E) : ∃ n : ℕ, (n : E) = f := by
  have := IsSimpleModule.nontrivial R V
  have := prime_char p I
  have := end_finite R V
  have := end_char (p := p) R V
  have : Module.Finite E V := Module.Finite.of_finite
  exact prime_scalars (toModuleEnd E (S := R) V)
    Module.Finite.toModuleEnd_moduleEnd_surjective f

/-- One rank-one operator suffices for scalar extension. -/
theorem prime_line :
    ∃ (r : R) (s : V), s ≠ 0 ∧ r • s = s ∧ ∀ v : V, ∃ m : ℕ, r • v = m • s := by
  have := IsSimpleModule.nontrivial R V
  have := end_finite R V
  have : Module.Finite E V := Module.Finite.of_finite
  obtain ⟨s,c,hc⟩ := unit_pair E V
  have hρ : Function.Surjective (toModuleEnd E (S := R) V) :=
    Module.Finite.toModuleEnd_moduleEnd_surjective
  obtain ⟨r,hr⟩ := hρ (c.smulRight s)
  have he (v : V) : r • v = c v • s := DFunLike.congr_fun hr v
  refine ⟨r,s,?_,by rw [he,hc,one_smul],?_⟩
  · intro hs
    rw [hs,map_zero] at hc
    exact zero_ne_one hc
  intro v
  obtain ⟨m,hm⟩ := prime_split p I V (c v)
  exact ⟨m,by rw [he,← hm,Nat.cast_smul_eq_nsmul]⟩

end
end CommutingLifts.LieVertices.SplitSym
