import DotLie39.SmithFaithfulSixFactors
import CommutingLifts.LieVerticesRightFormula

/-!
# Right-action integer primary blocks at the actual degree-six orbit

The original right-action theorem identifies ring-of-integers torsion.
This auxiliary integral readout reindexes the same rows by rational
prime and reads each original cyclotomic residue as an integer module.
-/
namespace DotLie39
open CommutingLifts LieVertices Dynkin Higher Smith CycleCount OrbitTorsion
open Module NumberField
open scoped Classical

noncomputable section

section
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
  {K : Type} [Field K] [CharZero K] [Algebra R K]
  {V X : Type} [AddCommGroup V] [Module R V] {n m : ℕ} [Fintype X]
  [MulAction (Sn n) X] {τ : Representation R (Sn n)ᵐᵒᵖ V}
  (u : RightAction.Lines τ X)
  (hK : Function.Injective (algebraMap R K))
  (hn : 1 ≤ n) (hm : m ≠ 0) (hc : ∀ g x, (u.c g x)^m = 1)
  {ξ : K} (hξ : IsPrimitiveRoot ξ n)
  [Module.Finite ℤ R] [Module.Free ℤ R]
  (z : ℕ → R) (hz : ∀ p, p ∈ m.primeFactors → IsPrimitiveRoot (z p) p)

include hK hn hm hc hξ hz in
/-- The right Dynkin operator's actual integral torsion, read by
rational prime with its true orbit index and residue degree. -/
theorem right_integer_columns :
    Nonempty (Submodule.torsion R (V ⧸ (RightAction.acting τ (element R n)).range)
      ≃ₗ[ℤ] (∀ q : ↥m.primeFactors, Lost (RightAction.lines u) ξ q.val →
        Fin (finrank ℤ R / (q.val-1)) → ZMod q.val)) := by
  obtain ⟨e⟩ := RightAction.torsion hK u hn hm hc hξ z hz
  let f := OrbitTorsion.flip (RightAction.lines u) hn hm
    (fun g x => hc g (g • x)) hξ (fun q => CycloQuot.Residue (z q))
  have comp (q : ↥m.primeFactors) :
      CycloQuot.Residue (z q.val) ≃ₗ[ℤ] (Fin (finrank ℤ R / (q.val-1)) → ZMod q.val) := by
    let _ : Fact q.val.Prime := ⟨(Nat.mem_primeFactors.mp q.property).1⟩
    exact CycloQuot.residueEquiv (hz _ q.property)
  exact ⟨((e.trans f.symm).restrictScalars ℤ).trans
    (LinearEquiv.piCongrRight fun q => LinearEquiv.piCongrRight (fun _ => comp q))⟩
end

namespace SmithFaithfulSix

abbrev PrimeSix := ↥(6 : ℕ).primeFactors
def primeSixTwo : PrimeSix := ⟨2,Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩⟩
def primeSixThree : PrimeSix := ⟨3,Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩⟩

theorem prime_six_two_or_three (q : PrimeSix) : q = primeSixTwo ∨ q = primeSixThree := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp q.property
  have hd' : q.val ∣ 2*3 := hd
  rcases hp.dvd_mul.mp hd' with hd2 | hd3
  · exact Or.inl (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2))
  · exact Or.inr (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3))

/-- The product of exactly two rational-primary blocks. -/
def primarySixProduct (W : PrimeSix → Type) [∀ q, AddCommGroup (W q)] [∀ q, Module ℤ (W q)] :
    (∀ q, W q) ≃ₗ[ℤ] W primeSixTwo × W primeSixThree := by
  let g (a : W primeSixTwo × W primeSixThree) (q : PrimeSix) : W q :=
    if he : q = primeSixTwo then he.symm ▸ a.1
    else (Or.resolve_left (prime_six_two_or_three q) he).symm ▸ a.2
  have he : primeSixThree ≠ primeSixTwo := fun h => by cases (congrArg Subtype.val h)
  refine {
    toFun := fun a => (a primeSixTwo,a primeSixThree)
    invFun := g
    left_inv := ?_
    right_inv := ?_
    map_add' := fun a b => rfl
    map_smul' := fun r a => rfl }
  · intro a
    funext q
    rcases prime_six_two_or_three q with rfl | rfl <;> simp [g,he]
  · intro a
    apply Prod.ext <;> simp [g,he]

/-- Flatten a finite rectangular family to its actual number of coordinates. -/
def rectangularFamily {I J : Type} [Fintype I] [Fintype J] (U : Type)
    [AddCommGroup U] [Module ℤ U] (k : ℕ) (h : Fintype.card I * Fintype.card J = k) :
    (I → J → U) ≃ₗ[ℤ] (Fin k → U) := by
  let e : (I × J) ≃ Fin k := Fintype.equivOfCardEq (by simpa using h)
  refine {
    toFun := fun a q => a (e.symm q).1 (e.symm q).2
    invFun := fun a i j => a (e (i,j))
    left_inv := fun a => by funext i j; simp
    right_inv := fun a => by funext q; simp
    map_add' := fun a b => rfl
    map_smul' := fun r a => rfl }
end SmithFaithfulSix
end
end DotLie39
