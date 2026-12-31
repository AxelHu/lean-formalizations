module
public import CommutingLifts.LieVerticesWordTransversals

/-!
# A faithful model of the normalizer quotient algebra on transversal words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open Dynkin Actual MonoidAlgebra Equiv

variable {K : Type} [Field K] {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n}

namespace Frame

variable (F : Frame P z m)


def both (K : Type) [Field K] (z : Sn n) (v : List (Letter n)) :=
  letterWord K v + letterWord K (v.map z)

include F in
theorem opposite (v : List (Letter n)) : both K z (v.map z) = both K z v := by
  rw [both, both, map_twice F.pair.sq,add_comm]

def atom (F : Frame P z m) (q : Weyl P) : W K (Letter n) :=
  both K z (F.trans q.out)

theorem atom_rep (g : NormGroup P) :
    F.atom (K := K) (toWeyl P g) = both K z (F.trans g) := by
  have he : toWeyl P g = toWeyl P (toWeyl P g).out :=
    (Quotient.out_eq _).symm
  rw [atom]
  rcases (F.quotient_sides _ _).mp he with h|h
  · rw [h]
  · rw [h,F.opposite]

def code (F : Frame P z m) : MonoidAlgebra K (Weyl P) →ₗ[K] W K (Letter n) :=
  (Finsupp.linearCombination K F.atom).comp (coeffLinearEquiv K).toLinearMap

theorem code_atom (q : Weyl P) : F.code (of K _ q) = F.atom q := by
  change Finsupp.linearCombination K F.atom (of K _ q).coeff = _
  rw [of_apply,coeff_single,Finsupp.linearCombination_single,one_smul]

theorem code_at (g : NormGroup P) (r : MonoidAlgebra K (Weyl P)) :
    atWord (F.trans g) (F.code r) = r.coeff (toWeyl P g) := by
  induction r using MonoidAlgebra.induction_on with
  | of q =>
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
    change atWord _ (F.code (of K _ (toWeyl P h))) = (of K _ (toWeyl P h)).coeff (toWeyl P g)
    rw [F.code_atom,F.atom_rep,both,map_add,at_word,at_word,of_apply,coeff_single,
      Finsupp.single_apply]
    by_cases e : toWeyl P h = toWeyl P g
    · rw [← e,ite_eq_left rfl]
      rcases (F.quotient_sides h g).mp e with he|he
      · rw [he,ite_eq_left rfl,ite_eq_right (Ne.symm (F.sides_ne h)),add_zero]
      · rw [he,ite_eq_right (F.sides_ne h),ite_eq_left rfl,zero_add]
    · have ht := mt (F.quotient_sides h g).mpr e
      rw [ite_eq_right (fun he => ht (Or.inl he.symm)),
        ite_eq_right (fun he => ht (Or.inr he.symm)),add_zero]
      rw [ite_eq_right (Ne.symm e)]
  | add x y hx hy => rw [map_add,map_add,hx,hy];rfl
  | smul r x hx => rw [map_smul,map_smul,hx];rfl

theorem injective : Function.Injective (F.code (K := K)) := by
  intro u v he
  apply (coeffLinearEquiv K).injective
  ext q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  change u.coeff (toWeyl P g) = v.coeff (toWeyl P g)
  rw [← F.code_at,← F.code_at,he]

theorem translate (g : NormGroup P) (r : MonoidAlgebra K (Weyl P)) :
    F.code (of K _ (toWeyl P g) * r) = subst g.val (F.code r) := by
  induction r using MonoidAlgebra.induction_on with
  | of q =>
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
    change F.code (of K _ (toWeyl P g) * of K _ (toWeyl P h)) =
      subst g.val (F.code (of K _ (toWeyl P h)))
    rw [← map_mul, ← map_mul, F.code_atom,F.code_atom,F.atom_rep,F.atom_rep,
      F.trans_mul,both,both,map_add,subst_word,subst_word,List.map_map,List.map_map]
    rw [show z ∘ g.val = g.val ∘ z from congrArg DFunLike.coe (Involution.central F.pair g).symm]
  | add x y hx hy => rw [mul_add,map_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [Algebra.mul_smul_comm,map_smul,map_smul,map_smul,hx]

end Frame

end Word

end LieVertices

end
end CommutingLifts
