module

public import CommutingLifts.LieVerticesSplitSymPermutation
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The image of the permutation group algebra over the prime field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SplitSym
noncomputable section

open Module Finset
open scoped Classical

variable {I E V : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    [Field E] [CharP E p] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

abbrev PrimeAlgebra (p : ℕ) (I : Type) := MonoidAlgebra (ZMod p) (Equiv.Perm I)

omit [Fintype I] in
theorem prime_smul (c : ZMod p) (u : PrimeAlgebra p I) :
    c • u = c.val • u := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]

/-- No scalar-extension structure is needed on the ring map. -/
theorem trace_nat (ρ : PrimeAlgebra p I →+* End E V) (u : PrimeAlgebra p I) :
    ∃ m : ℕ, (m : E) = LinearMap.trace E V (ρ u) := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    let τ := ρ.toMonoidHom.comp (MonoidAlgebra.of (ZMod p) (Equiv.Perm I))
    exact fixed_nat (trace_fixed (p := p) τ g)
  | add _ _ ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    exact ⟨m+n,by rw [map_add,map_add,Nat.cast_add,hm,hn]⟩
  | smul r x ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨r.val*m,by rw [prime_smul,map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_mul,hm]⟩

theorem unit_pair (E V : Type) [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [Nontrivial V] :
    ∃ (s : V) (c : V →ₗ[E] E), c s = 1 := by
  let b := finBasis E V
  let i : Fin (finrank E V) := ⟨0,Module.finrank_pos⟩
  exact ⟨b i,b.coord i,by rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]⟩

theorem trace_onto (E V : Type) [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [Nontrivial V] :
    Function.Surjective (LinearMap.trace E V) := by
  obtain ⟨s,c,hc⟩ := unit_pair E V
  intro x
  exact ⟨c.smulRight (x • s),by rw [LinearMap.trace_smulRight,map_smul,hc,smul_eq_mul,mul_one]⟩

theorem prime_scalars [Nontrivial V] (ρ : PrimeAlgebra p I →+* End E V)
    (hρ : Function.Surjective ρ) (x : E) : ∃ m : ℕ, (m : E) = x := by
  obtain ⟨f,rfl⟩ := trace_onto E V x
  obtain ⟨u,rfl⟩ := hρ f
  exact trace_nat ρ u

end
end CommutingLifts.LieVertices.SplitSym
