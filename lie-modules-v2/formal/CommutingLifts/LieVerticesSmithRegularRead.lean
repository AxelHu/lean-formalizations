module

public import CommutingLifts.LieVerticesSmithSigns
public import CommutingLifts.LieVerticesSmithOrbitTrace

/-!
# Equivariant families in the regular lattice

On a permutation module the coefficient of g in the regular
family at x is the value at g⁻¹ x. This works simultaneously on
all orbits. Evaluation at the identity is the inverse.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Signs

variable (G : Type) [Group G] [Fintype G] {X : Type} [MulAction G X]

def readAt (x : X) : (X → ℤ) →ₗ[ℤ] A ℤ G :=
  (MonoidAlgebra.basis G ℤ).equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun g : G => LinearMap.proj (R := ℤ) (g⁻¹ • x))

theorem read_coeff (v : X → ℤ) (x : X) (g : G) :
    (readAt G x v).coeff g = v (g⁻¹ • x) := by
  let b := MonoidAlgebra.basis G ℤ
  change b.equivFun (b.equivFun.symm (fun t => v (t⁻¹ • x))) g = _
  rw [b.equivFun.apply_symm_apply]

theorem read_move (v : X → ℤ) (g : G) (x : X) :
    readAt G (g • x) v = regular ℤ G g (readAt G x v) := by
  apply MonoidAlgebra.ext
  ext k
  rw [read_coeff,regular_coeff,read_coeff,mul_inv_rev,inv_inv,mul_smul]

theorem evaluate (u : X → A ℤ G)
    (hu : ∀ (g : G) (x : X), u (g • x) = regular ℤ G g (u x)) (x : X) :
    readAt G x (fun y => (u y).coeff 1) = u x := by
  apply MonoidAlgebra.ext
  ext g
  rw [read_coeff,hu,regular_coeff,inv_inv,mul_one]

theorem read_injective {v w : X → ℤ} (h : ∀ x : X, readAt G x v = readAt G x w) : v = w := by
  funext x
  have he := congrArg (fun t : A ℤ G => t.coeff 1) (h x)
  simp only [read_coeff,inv_one,one_smul] at he
  exact he

theorem read_pull (v : X → ℤ) (x : X) (w : A ℤ G) :
    readAt G x ((plain G X).pull ℤ w v) = readAt G x v * w := by
  induction w using MonoidAlgebra.induction_on with
  | of h =>
    apply MonoidAlgebra.ext
    ext g
    rw [pull_basis,read_coeff,plain_apply,of_apply,coeff_mul_single_apply,
      read_coeff,mul_one,mul_inv_rev,inv_inv,mul_smul]
  | add a b ha hb => rw [map_add,LinearMap.add_apply,map_add,ha,hb,mul_add]
  | smul r a ha =>
    rw [map_smul,LinearMap.smul_apply,map_smul,ha,Algebra.mul_smul_comm]

end
end CommutingLifts.LieVertices.Smith
