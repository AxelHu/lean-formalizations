module

public import CommutingLifts.LieVerticesSmithAction

/-!
# Integral signed permutation actions, in both conventions

A sign attached to g and x sends the basis vector at x to
the signed basis vector at g x. The right action is pullback.
All constructions use the given integral group-ring element,
even when the matrix is read in another coefficient ring.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra

structure Signs (G X : Type) [Group G] [MulAction G X] where
  sign : G → X → ℤˣ
  one : ∀ x, sign 1 x = 1
  mul : ∀ g h x, sign (g*h) x = sign g (h • x) * sign h x

namespace Signs

variable {G X : Type} [Group G] [MulAction G X]

def plain (G X : Type) [Group G] [MulAction G X] : Signs G X :=
  ⟨fun _ _ => 1,fun _ => rfl,fun _ _ _ => (one_mul _).symm⟩

variable (s : Signs G X)

theorem alternatives (g : G) (x : X) :
    s.sign g x = 1 ∨ s.sign g x = -1 := Int.units_eq_one_or _

theorem inverse (g : G) (x : X) : s.sign g⁻¹ (g • x) = s.sign g x := by
  have h := s.mul g⁻¹ g x
  rw [inv_mul_cancel,s.one] at h
  have e := inv_eq_of_mul_eq_one_left h.symm
  rw [← e]
  rcases s.alternatives g x with ha | ha <;> simp [ha]

variable (R : Type) [CommRing R]

def step (g : G) : End R (X → R) where
  toFun v x := (s.sign g x).val • v (g • x)
  map_add' x y := by ext; simp [smul_add]
  map_smul' r v := by
    funext x
    change (s.sign g x).val • (r • v (g • x)) = r • (s.sign g x).val • v (g • x)
    exact smul_comm _ _ _

theorem step_apply (g : G) (v : X → R) (x : X) :
    s.step R g v x = (s.sign g x).val • v (g • x) := rfl

theorem step_one : s.step R 1 = 1 := by
  apply LinearMap.ext
  intro v
  funext x
  rw [step_apply,s.one,one_smul,Units.val_one,one_smul,one_apply_eq_self]

theorem step_mul (g h : G) : s.step R (g*h) = s.step R h * s.step R g := by
  apply LinearMap.ext
  intro v
  funext x
  rw [step_apply,s.mul,Units.val_mul,mul_smul,mul_smul,mul_apply_eq_comp,
    step_apply,step_apply,smul_comm]

def pull : A ℤ G →ₗ[ℤ] End R (X → R) :=
  (MonoidAlgebra.basis G ℤ).constr ℤ (s.step R)

def push : A ℤ G →ₗ[ℤ] End R (X → R) :=
  (MonoidAlgebra.basis G ℤ).constr ℤ (fun g => s.step R g⁻¹)

theorem pull_basis (g : G) : s.pull R (of ℤ G g) = s.step R g :=
  Basis.constr_basis _ _ _ _

theorem push_basis (g : G) : s.push R (of ℤ G g) = s.step R g⁻¹ :=
  Basis.constr_basis _ _ _ _

theorem plain_apply (g : G) (v : X → R) (x : X) :
    (plain G X).step R g v x = v (g • x) := one_smul ℤ _

end Signs

end
end CommutingLifts.LieVertices.Smith
