import DotLie39.SmithFaithfulSixCensus

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open scoped Classical

/-- Explicit identification of the actual Dynkin alphabet with
the six zero-based letters used by the certificate. -/
def letterSix:Fin 6≃Letter 6 where
  toFun i:=⟨i.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  invFun x:=⟨x.val-1,by have H:=Finset.mem_Icc.mp x.property;omega⟩
  left_inv i:=by apply Fin.ext;simp
  right_inv x:=by
    apply Subtype.ext
    have H:=Finset.mem_Icc.mp x.property
    simp only
    change x.val-1+1=x.val
    omega

def firstLetter:Letter 6:=letterSix 0
def longCycle:Sn 6:=cycle 6 6

theorem longCycle_pow_letter (k i:Fin 6):
    (letterSix.symm ((longCycle^k.val) (letterSix i))).val=(i.val+6-k.val)%6:=by
  fin_cases k <;> fin_cases i <;> decide

/-- Actual normalizing exponent: the value of the first letter
is precisely the power of the inverse long cycle needed to return it. -/
def normalizeExponent (g:Sn 6):Fin 6:=letterSix.symm (g firstLetter)
def normalize (g:Sn 6):Sn 6:=longCycle^(normalizeExponent g).val*g

theorem normalize_first (g:Sn 6):normalize g firstLetter=firstLetter:=by
  apply letterSix.symm.injective
  apply Fin.ext
  change (letterSix.symm ((longCycle^(normalizeExponent g).val) (g firstLetter))).val=0
  have HE:letterSix (normalizeExponent g)=g firstLetter:=letterSix.apply_symm_apply _
  rw [←HE,longCycle_pow_letter]
  omega

theorem normalize_decomposition (g:Sn 6):
    g=longCycle^(-(normalizeExponent g).val:ℤ)*normalize g:=by
  unfold normalize
  rw [←mul_assoc,←zpow_natCast,←zpow_add,neg_add_cancel,zpow_zero,one_mul]

/-- A power of the full actual cycle fixing the first letter is
the identity. This is the freeness needed by canonical cosets. -/
theorem cycle_power_first_identity (k:ℤ)
    (h:(longCycle^k) firstLetter=firstLetter):longCycle^k=1:=by
  have HO:orderOf longCycle=6:=Kly.cycle_order (by decide)
  have H6:longCycle^(6:ℤ)=1:=by
    change longCycle^((6:ℕ):ℤ)=1
    rw [zpow_natCast]; exact Kly.full_period (n:=6) (by decide)
  have HP:longCycle^k=longCycle^(k%6):=by
    conv_lhs => rw [←Int.emod_add_mul_ediv k 6,zpow_add,zpow_mul]
    rw [H6,one_zpow,mul_one]
  let i:Fin 6:=⟨(k%6).toNat,by
    have H1:=Int.emod_nonneg k (by decide: (6:ℤ)≠0)
    have H2:=Int.emod_lt_of_pos k (by decide: (0:ℤ)<6)
    omega⟩
  have HI:(k%6)=(i.val:ℤ):=by
    unfold i
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
  rw [HP,HI,zpow_natCast] at h ⊢
  have H:=longCycle_pow_letter i 0
  have HE:(letterSix.symm ((longCycle^i.val) firstLetter)).val=0:=by rw [h];rfl
  change (letterSix.symm ((longCycle^i.val) firstLetter)).val=(0+6-i.val)%6 at H
  rw [HE] at H
  have hzero:i.val=0:=by omega
  rw [hzero,pow_zero]

end DotLie39.SmithFaithfulSix
