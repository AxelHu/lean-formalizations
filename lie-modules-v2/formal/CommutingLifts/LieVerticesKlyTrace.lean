module

public import CommutingLifts.LieVerticesDynkin
public import Mathlib.LinearAlgebra.Trace

/-!
# Comparing group-algebra projections by the regular trace
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K G : Type} [Field K] [Group G]

theorem cyclic_coeff (a b : MonoidAlgebra K G) :
    (a * b).coeff 1 = (b * a).coeff 1 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_mul_single_apply,one_mul,mul_one,one_mul,mul_one]
  | add x y hx hy =>
    rw [add_mul,mul_add,MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_add,add_apply,add_apply,hx,hy]
  | smul r x ih =>
    rw [smul_mul_assoc,mul_smul_comm,MonoidAlgebra.coeff_smul,MonoidAlgebra.coeff_smul,
      smul_apply,smul_apply,ih]

variable [Fintype G]

theorem regular_trace (x : MonoidAlgebra K G) :
    LinearMap.trace K _ (LinearMap.mulLeft K x) = Fintype.card G • x.coeff 1 := by
  rw [LinearMap.trace_eq_matrix_trace K (MonoidAlgebra.basis G K),Matrix.trace]
  conv_rhs => rw [← card_univ,← sum_const]
  apply sum_congr rfl
  intro g _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,LinearMap.mulLeft_apply,
    MonoidAlgebra.basis_apply]
  change (x * MonoidAlgebra.single g 1).coeff g = _
  rw [MonoidAlgebra.coeff_mul_single_apply,mul_inv_cancel,mul_one]

variable [CharZero K]

theorem idempotent_zero {x : MonoidAlgebra K G} (h : IsIdempotentElem x)
    (h₀ : x.coeff 1 = 0) : x = 0 := by
  let : FiniteDimensional K (MonoidAlgebra K G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G K)
  have hp : IsIdempotentElem (LinearMap.mulLeft K x) := by
    apply LinearMap.ext
    intro y
    rw [mul_apply_eq_comp,LinearMap.mulLeft_apply,LinearMap.mulLeft_apply,← mul_assoc,h.eq]
  have hh := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hp (by
    rw [regular_trace,h₀,smul_zero])
  simpa only [LinearMap.mulLeft_apply,mul_one,LinearMap.zero_apply] using
    LinearMap.congr_fun hh 1

/-- For projections with the same regular trace the two one-sided
identities suffice. No extension of maps from submodules is necessary. -/
theorem absorb {w u e : MonoidAlgebra K G} (hw : IsIdempotentElem w)
    (he : IsIdempotentElem e) (hwu : w*u = w) (heu : e*u = u)
    (ht : w.coeff 1 = e.coeff 1) : u*w*e = e := by
  let q := u*w*e
  have eq : e*q = q := by rw [show q = u*w*e from rfl,← mul_assoc,← mul_assoc,heu]
  have qe : q*e = q := by rw [show q = u*w*e from rfl,mul_assoc,he.eq]
  have qu : q*u = u*w := by rw [show q = u*w*e from rfl,mul_assoc,heu,mul_assoc,hwu]
  have qq : q*q = q := by
    calc q*q = q*(u*w*e) := rfl
         _ = u*w*e := by rw [← mul_assoc,← mul_assoc,qu,mul_assoc u w w,hw.eq]
  have hp : IsIdempotentElem (e-q) := by
    rw [IsIdempotentElem,sub_mul,mul_sub,mul_sub,he.eq,eq,qe,qq,sub_self,sub_zero]
  have hq : q.coeff 1 = e.coeff 1 := by
    rw [show q = u*w*e from rfl,cyclic_coeff,← mul_assoc,heu,cyclic_coeff,hwu,ht]
  exact (sub_eq_zero.mp (idempotent_zero hp (by
    rw [MonoidAlgebra.coeff_sub,sub_apply,hq,sub_self]))).symm

end
end CommutingLifts.LieVertices.Kly
