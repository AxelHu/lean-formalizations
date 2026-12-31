module

public import CommutingLifts.LieVerticesSplitSymDensity

/-!
# Capturing a prime-field line inside an arbitrary nonzero module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SplitSym
noncomputable section

open Module Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem finite_simple_submodule (A V : Type) [Ring A] [Finite A] [AddCommGroup V]
    [Module A V] [Nontrivial V] :
    ∃ S : Submodule A V, Finite S ∧ IsSimpleModule A S := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let C := A ∙ x
  have : Nontrivial C := Submodule.nontrivial_span_singleton hx
  have : Finite C := by
    let toOrbit : A → C := fun r =>
      ⟨r • x,Submodule.mem_span_singleton.mpr ⟨r,rfl⟩⟩
    apply Finite.of_surjective toOrbit
    intro u
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp u.property
    exact ⟨r,Subtype.ext hr⟩
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule A C)
  have : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hS
  let e := S.equivMapOfInjective C.subtype C.subtype_injective
  exact ⟨S.map C.subtype,Finite.of_injective e.symm e.symm.injective,
    IsSimpleModule.congr e.symm⟩

/-- The ambient module need not be finite. Only a single cyclic orbit
over the finite group algebra is used. -/
theorem orbit_line (p : ℕ) [Fact p.Prime] (I V : Type) [Fintype I] [AddCommGroup V]
    [Module (PrimeAlgebra p I) V] [Nontrivial V] :
    ∃ (r : PrimeAlgebra p I) (s : V), s ≠ 0 ∧ r • s = s ∧
      ∀ t : PrimeAlgebra p I, ∃ m : ℕ, r • (t • s) = m • s := by
  have := prime_finite p I
  obtain ⟨S,hf,hs⟩ := finite_simple_submodule (PrimeAlgebra p I) V
  obtain ⟨r,s,hs',hr,h⟩ := prime_line p I S
  refine ⟨r,s.val,fun he => hs' (Subtype.ext he),congrArg Subtype.val hr,?_⟩
  intro t
  obtain ⟨m,hm⟩ := h (t • s)
  exact ⟨m,congrArg Subtype.val hm⟩

variable {I K : Type} [Field K] [CharP K p]

def extendCoeffs (p : ℕ) [Fact p.Prime] (I K : Type) [Field K] [CharP K p] :
    PrimeAlgebra p I →+* MonoidAlgebra K (Equiv.Perm I) :=
  MonoidAlgebra.mapRingHom _ (ZMod.castHom (dvd_refl p) K)

theorem extendCoeffs_of (g : Equiv.Perm I) :
    extendCoeffs p I K (MonoidAlgebra.of (ZMod p) _ g) = MonoidAlgebra.of K _ g := by
  rw [extendCoeffs,MonoidAlgebra.of_apply,MonoidAlgebra.mapRingHom_single,map_one,
    MonoidAlgebra.of_apply]

end
end CommutingLifts.LieVertices.SplitSym
