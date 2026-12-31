module

public import CommutingLifts.LieVerticesCycleCountExponent
public import CommutingLifts.LieVerticesHigherMonomial

/-!
# Powering a coefficient cocycle on the same module and the same basis
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Higher MulAction
open scoped Classical

variable {G R M X : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    [MulAction G X] {τ : Representation R G M} (b : Monomial τ X)

def poweredRep (e : ℕ) : Representation R G M where
  toFun g := b.basis.constr R fun x => ((b.c g x)^e : Rˣ).val • b.basis (g • x)
  map_one' := by
    apply b.basis.ext
    intro x
    rw [Basis.constr_basis,b.c_one,one_pow,Units.val_one,one_smul,one_smul,one_apply_eq_self]
  map_mul' g h := by
    apply b.basis.ext
    intro x
    rw [Basis.constr_basis,mul_apply_eq_comp,Basis.constr_basis,
      map_smul (b.basis.constr R _),Basis.constr_basis,
      b.c_mul,mul_pow,Units.val_mul,mul_smul,mul_smul,smul_comm]

def powered (e : ℕ) : Monomial (poweredRep b e) X where
  basis := b.basis
  c g x := (b.c g x)^e
  move _ x := b.basis.constr_basis R _ x

def stripped (p m : ℕ) : Monomial (poweredRep b (stripExponent p m)) X :=
  powered b (stripExponent p m)

theorem powered_coeff (e : ℕ) (g : G) (x : X) : (powered b e).c g x = (b.c g x)^e := rfl

theorem stripped_basis (p m : ℕ) : (stripped b p m).basis = b.basis := rfl

theorem stripped_coeff (p m : ℕ) (g : G) (x : X) :
    (stripped b p m).c g x = (b.c g x) ^ stripExponent p m := rfl

variable {p m : ℕ}

theorem stripped_power (p : ℕ) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) (g : G) (x : X) :
    ((stripped b p m).c g x)^primeComplement p m = 1 :=
  strip_power p hm (hc g x)

theorem stripped_coprime (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1)
    (g : G) (x : X) : p.Coprime (orderOf ((stripped b p m).c g x)) :=
  stripped_order hp hm (hc g x)

theorem residue_coeff {F : Type*} [CommRing F] [IsReduced F] [Fact p.Prime] [CharP F p]
    (φ : R →+* F) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) (g : G) (x : X) :
    φ ((stripped b p m).c g x : R) = φ (b.c g x : R) := by
  rw [stripped_coeff,Units.val_pow_eq_pow_val,map_pow]
  apply residue_power hm
  rw [← map_pow,← Units.val_pow_eq_pow_val,hc,Units.val_one,map_one]

end
end CommutingLifts.LieVertices.CycleCount
