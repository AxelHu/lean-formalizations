import DotLie39.SmithFaithfulSixActualCount
import CommutingLifts.LieVerticesRightLines

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open Module MulOpposite
open scoped Classical
noncomputable section

theorem correction_cocycle (g h : Sn 6) :
    ((normalizeExponent g).val + (normalizeExponent (normalize g * h)).val) % 6 =
      (normalizeExponent (g*h)).val := by
  have H := longCycle_pow_letter (normalizeExponent g) (normalizeExponent (g*h))
  have E : letterSix (normalizeExponent (g*h)) = (g*h) firstLetter :=
    letterSix.apply_symm_apply _
  rw [E] at H
  change (normalizeExponent (normalize g*h)).val = _ at H
  omega

theorem correction_unit_cocycle {R : Type} [CommRing R] (z:Rˣ) (hz:z^6=1)
    (g h:Sn 6) :
    z^(normalizeExponent g).val * z^(normalizeExponent (normalize g*h)).val =
      z^(normalizeExponent (g*h)).val := by
  rw [←pow_add,←correction_cocycle g h]
  generalize (normalizeExponent g).val + (normalizeExponent (normalize g*h)).val = n
  conv_lhs => rw [←Nat.mod_add_div n 6, pow_add, pow_mul, hz, one_pow, mul_one]

def faithfulBasis (R:Type) [CommRing R] : Basis Normalized R (Normalized→R) :=
  Pi.basisFun R Normalized

def faithfulMove {R:Type} [CommRing R] (z:Rˣ) (g:Sn 6) :
    (Normalized→R) →ₗ[R] (Normalized→R) :=
  (faithfulBasis R).constr R (fun x =>
    ((z^(normalizeExponent (x.val*g)).val : Rˣ):R) • faithfulBasis R (g⁻¹ • x))

theorem faithfulMove_basis {R:Type} [CommRing R] (z:Rˣ) (g:Sn 6) (x:Normalized) :
    faithfulMove z g (faithfulBasis R x) =
      ((z^(normalizeExponent (x.val*g)).val : Rˣ):R) • faithfulBasis R (g⁻¹ • x) :=
  Basis.constr_basis _ _ _ _

def faithfulRepresentation {R:Type} [CommRing R] (z:Rˣ) (hz:z^6=1) :
    Representation R (Sn 6)ᵐᵒᵖ (Normalized→R) where
  toFun g := faithfulMove z g.unop
  map_one' := by
    apply (faithfulBasis R).ext
    intro x
    change faithfulMove z 1 (faithfulBasis R x) = faithfulBasis R x
    rw [faithfulMove_basis]
    have E : (normalizeExponent (x.val*1)).val = 0 := by
      rw [mul_one]
      change (letterSix.symm (x.val firstLetter)).val=0
      rw [x.property]
      rfl
    rw [E,pow_zero,Units.val_one,one_smul]
    simp only [inv_one,one_smul]
  map_mul' a b := by
    apply (faithfulBasis R).ext
    intro x
    change faithfulMove z (b.unop*a.unop) (faithfulBasis R x) =
      faithfulMove z a.unop (faithfulMove z b.unop (faithfulBasis R x))
    rw [faithfulMove_basis z (b.unop*a.unop) x,faithfulMove_basis z b.unop x]
    rw [LinearMap.map_smul,faithfulMove_basis z a.unop (b.unop⁻¹ • x),smul_smul]
    have E : (b.unop⁻¹ • x : Normalized).val = normalize (x.val*b.unop) := by
      change normalize (x.val*b.unop⁻¹⁻¹)=_
      rw [inv_inv]
    rw [E]
    have EI : (b.unop*a.unop)⁻¹ • x = a.unop⁻¹ • (b.unop⁻¹ • x) := by rw [mul_inv_rev,mul_smul]
    rw [EI]
    have H := correction_unit_cocycle z hz (x.val*b.unop) a.unop
    rw [mul_assoc] at H
    rw [←Units.val_mul,H]

def faithfulLines {R:Type} [CommRing R] (z:Rˣ) (hz:z^6=1) :
    RightAction.Lines (faithfulRepresentation z hz) Normalized where
  a := faithfulBasis R
  c g x := z^(normalizeExponent (x.val*g)).val
  move g x := faithfulMove_basis z g x

theorem faithfulLines_period {R:Type} [CommRing R] (z:Rˣ) (hz:z^6=1)
    (g:Sn 6) (x:Normalized) :
    (faithfulLines z hz).c g x ^ 6 = 1 := by
  change (z^(normalizeExponent (x.val*g)).val)^6=1
  rw [←pow_mul,mul_comm,pow_mul,hz,one_pow]

end
end DotLie39.SmithFaithfulSix
