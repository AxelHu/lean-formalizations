module
public import CommutingLifts.LieVerticesGreenEvaluation

/-!
# A global map to induced functions which absorbs the common sign character.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green
namespace Cells

variable {G X K : Type} [Group G] {P : Subgroup G} [MulAction P X]
open Bundle

variable [Fintype G] [Fintype X] [Field K] [DecidableEq X] (a : Box.System P K X)
    {S : Type} [AddCommGroup S] [Module K S] (e : a.H ≃ₗ[K] S)

local notation "D" => induced a

variable [Module (MonoidAlgebra K P) S] [IsScalarTower K (MonoidAlgebra K P) S]
    (χ : G →* K) (hs : ∀ u, χ u * χ u = 1)
    (he : ∀ p : P, FlagAction.read a.square e (cyclePerm (toPerm p) (a.hd p)) =
      χ p.val • act K P S p)

theorem signal_mem (v : (induced a).H) (he : ∀ p : P,
    FlagAction.read a.square e (cyclePerm (toPerm p) (a.hd p)) = χ p.val • act K P S p) :
    (fun g => χ g • coord a e g v) ∈ indSpace K P S := by
  intro g p
  dsimp only
  rw [coord_cell,he,LinearMap.smul_apply,Subgroup.coe_inv,map_mul,
    smul_smul,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  exact smul_comm _ _ _

def signal (he : ∀ p : P, FlagAction.read a.square e (cyclePerm (toPerm p) (a.hd p)) =
    χ p.val • act K P S p) :
    (induced a).H →ₗ[K] indSpace K P S where
  toFun v := ⟨fun g => χ g • coord a e g v,signal_mem a e χ v he⟩
  map_add' x y := Subtype.ext (funext (fun g => by
    change χ g • coord a e g (x+y) = χ g • coord a e g x + χ g • coord a e g y
    rw [map_add,smul_add]))
  map_smul' k x := Subtype.ext (funext (fun g => by
    change χ g • coord a e g (k • x) = k • χ g • coord a e g x
    rw [map_smul,smul_comm]))

def columns : (induced a).H ≃ₗ[K] (G ⧸ P → S) :=
  Window.family (induced a).square a.square e (Bundle.big a)

include hs in
theorem bijective : Function.Bijective (signal a e χ he) := by
  have hl (v : (induced a).H) (i : G ⧸ P) :
      χ (rep i) • (signal a e χ he v).val (rep i) = columns a e v i := by
    change χ (rep i) • χ (rep i) • coord a e (rep i) v = _
    rw [smul_smul,hs,one_smul,coord_rep]
    rfl
  constructor
  · intro x y h
    apply (columns a e).injective
    funext i
    rw [← hl,← hl,h]
  · intro f
    obtain ⟨v,hv⟩ := (columns a e).surjective (fun i => χ (rep i) • f.val (rep i))
    refine ⟨v,extract_bijective.injective ?_⟩
    funext i
    change χ (rep i) • coord a e (rep i) v = f.val (rep i)
    rw [coord_rep]
    change χ (rep i) • columns a e v i = _
    rw [hv]
    dsimp only
    rw [smul_smul,hs,one_smul]

def globalMap (hs : ∀ u, χ u * χ u = 1) (he : ∀ p : P,
    FlagAction.read a.square e (cyclePerm (toPerm p) (a.hd p)) = χ p.val • act K P S p) : (induced a).H ≃ₗ[K] indSpace K P S :=
  LinearEquiv.ofBijective _ (bijective a e χ hs he)

end Cells
end Green

end LieVertices

end
end CommutingLifts
