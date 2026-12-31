module

public import CommutingLifts.LieVerticesSplitSymFiniteLine

/-!
# One prime-field line suffices over any extension field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SplitSym
noncomputable section

open Module Finset
open scoped Classical

variable {I K D : Type} [Fintype I] [Field K] [AddCommGroup D] [Module K D]

local notation "R" => MonoidAlgebra K (Equiv.Perm I)

variable [Module (MonoidAlgebra K (Equiv.Perm I)) D]
    [IsScalarTower K (MonoidAlgebra K (Equiv.Perm I)) D]

/-- Take one line in a simple prime-field submodule. The operator projecting to
it still has image in the corresponding K-line on the enlarged cyclic module. -/
theorem extended_line (p : ℕ) [Fact p.Prime] [CharP K p] [Nontrivial D] :
    ∃ (r : R) (s : D), s ≠ 0 ∧ r • s = s ∧ ∀ t : R, ∃ a : K, r • (t • s) = a • s := by
  let e := extendCoeffs p I K
  let : Module (PrimeAlgebra p I) D := Module.compHom D e
  obtain ⟨r,s,hs,hr,h⟩ := orbit_line p I D
  refine ⟨e r,s,hs,hr,?_⟩
  intro t
  induction t using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨m,hm⟩ := h (MonoidAlgebra.of (ZMod p) _ g)
    change e r • (extendCoeffs p I K (MonoidAlgebra.of (ZMod p) _ g) • s) = m • s at hm
    rw [extendCoeffs_of] at hm
    exact ⟨m,by rw [Nat.cast_smul_eq_nsmul,hm]⟩
  | add _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [add_smul,smul_add,ha,hb,add_smul]⟩
  | smul a x ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨a*b,by rw [smul_assoc,smul_comm (e r) a,hb,mul_smul]⟩

variable [IsSimpleModule (MonoidAlgebra K (Equiv.Perm I)) D]

theorem projecting_line (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (r : R) (s : D), s ≠ 0 ∧ r • s = s ∧ ∀ y : D, ∃ a : K, r • y = a • s := by
  have := IsSimpleModule.nontrivial R D
  obtain ⟨r,s,hs,hr,h⟩ := extended_line (D := D) (I := I) (K := K) p
  refine ⟨r,s,hs,hr,?_⟩
  intro y
  obtain ⟨t,rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hs y
  exact h t

/-- Every simple module for the full symmetric group has scalar commutant.
The field need not be finite, perfect or algebraically closed. -/
theorem scalar_end (p : ℕ) [Fact p.Prime] [CharP K p] (h : End R D) :
    ∃ a : K, ∀ y, h y = a • y := by
  obtain ⟨r,s,hs,hr,hline⟩ := projecting_line (D := D) (I := I) (K := K) p
  obtain ⟨a,ha⟩ := hline (h s)
  rw [← h.map_smul,hr] at ha
  refine ⟨a,?_⟩
  intro y
  obtain ⟨t,rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hs y
  rw [LinearMap.toSpanSingleton_apply,h.map_smul,ha,smul_comm t a]

end
end CommutingLifts.LieVertices.SplitSym
