module

public import CommutingLifts.LieVerticesHigherFullSequence

/-!
# The character tensor product in the usual scalar action convention
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

open TensorProduct

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

namespace Character

variable (ρ : Rep R G A) (χ : G →* Rˣ)

theorem tensor_move : Equivariant (ρ.tprod (line χ)) (twistBy ρ χ)
    (TensorProduct.rid R A).toLinearMap := by
  intro g z
  induction z using TensorProduct.inductionOn with
  | tmul x r =>
    change ((χ g : R) * r) • (ρ g x) = twistBy ρ χ g (r • x)
    rw [twist_apply,map_smul,mul_smul]
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,map_add]

def tensorRelabel : Relabel (twistBy ρ χ) (ρ.tprod (line χ)) where
  φ := MulEquiv.refl G
  e := (TensorProduct.rid R A).symm
  move := by
    intro g x
    apply (TensorProduct.rid R A).injective
    change (TensorProduct.rid R A) ((TensorProduct.rid R A).symm (twistBy ρ χ g x)) =
      (TensorProduct.rid R A) (ρ.tprod (line χ) g ((TensorProduct.rid R A).symm x))
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor_move ρ χ g _).trans
      (congrArg (twistBy ρ χ g) ((TensorProduct.rid R A).apply_symm_apply x))).symm

end Character

namespace Ladder

variable {B H : Type} [CommGroup B] [Fintype B] [CommGroup H]
    {a : ℕ} {ρ : Rep R H A} (d : Ladder R B ρ a)
    [IsDomain R] [IsPrincipalIdealRing R]

def tensorTwist (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0)
    (hp : (Fintype.card B).Prime) (ζ : B →* Rˣ) (hζ : ζ s ≠ 1)
    (χ : H →* Rˣ) (hn : χ ≠ 1) :
    Series.Twist (ρ.tprod (Character.line χ)) (Fintype.card B) a (Character.q ζ s) :=
  (Character.tensorRelabel ρ χ).law (d.twist s hs hr hp ζ hζ χ hn)

def tensorPlain (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0) :
    Series.Plain (ρ.tprod (Character.line 1)) (Fintype.card B) (a+1) (Fintype.card B : R) := by
  apply (Character.tensorRelabel ρ 1).law
  rw [twist_trivial]
  exact d.plain s hs hr

end Ladder

end
end CommutingLifts.LieVertices.Higher
