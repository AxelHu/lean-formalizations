module

public import CommutingLifts.LieVerticesSmithPermutation

/-!
# Signed permutations by an unsigned double cover

Remember an orientation on each point. The anti-invariant function
embedding and the difference of its two values are equivariant,
and their composite is twice the identity. The same proof works for
every integral group-ring element with saturated unsigned images.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Dynkin

namespace Signs

variable {G X : Type} [Group G] [MulAction G X] (s : Signs G X)

@[instance_reducible] def orientation : MulAction G (X × ℤˣ) where
  smul g x := (g • x.1,s.sign g x.1 * x.2)
  one_smul x := by
    change ((1 : G) • x.1,s.sign 1 x.1 * x.2) = x
    rw [one_smul,s.one,one_mul]
  mul_smul g h x := by
    change ((g*h) • x.1,s.sign (g*h) x.1 * x.2) =
      (g • h • x.1,s.sign g (h • x.1) * (s.sign h x.1 * x.2))
    rw [mul_smul,s.mul,mul_assoc]

def embed (X : Type) : (X → ℤ) →ₗ[ℤ] (X × ℤˣ → ℤ) where
  toFun v x := x.2.val * v x.1
  map_add' u v := by funext x; simp [mul_add]
  map_smul' r v := by funext x; simp [mul_left_comm]

def project (X : Type) : (X × ℤˣ → ℤ) →ₗ[ℤ] (X → ℤ) where
  toFun v x := v (x,1) - v (x,-1)
  map_add' u v := by funext x; simp only [Pi.add_apply]; abel
  map_smul' r v := by funext x; simp [mul_sub]

theorem double (v : X → ℤ) : project X (embed X v) = (2 : ℤ) • v := by
  funext x
  simp [project,embed,two_mul]

theorem embed_step (g : G) (v : X → ℤ) :
    let := s.orientation
    embed X (s.step ℤ g v) = (plain G (X × ℤˣ)).step ℤ g (embed X v) := by
  let := s.orientation
  funext x
  rw [plain_apply]
  change x.2.val * ((s.sign g x.1).val * v (g • x.1)) =
    (s.sign g x.1 * x.2).val * v (g • x.1)
  rw [Units.val_mul,mul_comm _ x.2.val,mul_assoc]

theorem project_step (g : G) (v : X × ℤˣ → ℤ) :
    let := s.orientation
    project X ((plain G (X × ℤˣ)).step ℤ g v) = s.step ℤ g (project X v) := by
  let := s.orientation
  funext x
  change (plain G (X × ℤˣ)).step ℤ g v (x,1) -
    (plain G (X × ℤˣ)).step ℤ g v (x,-1) = _
  rw [plain_apply,plain_apply,step_apply]
  change v (g • x,s.sign g x * 1) - v (g • x,s.sign g x * -1) =
    (s.sign g x).val * (v (g • x,1) - v (g • x,-1))
  rcases s.alternatives g x with h | h <;> simp [h]

end Signs

end
end CommutingLifts.LieVertices.Smith
