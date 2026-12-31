module
public import CommutingLifts.LieVerticesAdjustLines
public import CommutingLifts.LieVerticesSpreadNumberField

/-!
# Only stabilizer characters matter for the positive cohomology theorem.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MulAction Smith Higher
namespace AdjustLines

variable {R G M X : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [MulAction G X] {τ : Rep R G M} (b : Monomial τ X)

theorem exponent {m : ℕ} (hm : ∀ x, ∀ z : stabilizer G x, (b.character x z)^m = 1)
    (g : G) (x : X) : ((normalized b).c g x)^m = 1 :=
  hm _ _

theorem finite_exponent [Fintype G] (g : G) (x : X) :
    ((normalized b).c g x)^Fintype.card G = 1 := by
  refine exponent b (fun y z => ?_) g x
  rw [← map_pow]
  have h : z ^ Fintype.card G = 1 := Subtype.ext (pow_card_eq_one (x := z.val))
  rw [h,map_one]

theorem unchanged (u : Monomial τ X) (y : X) (hy : ∀ x, ∃ c : Rˣ,
    u.basis x = (c : R) • b.basis x) :
    u.character y = b.character y := by
  apply MonoidHom.ext
  intro g
  obtain ⟨c,hc⟩ := hy y
  apply mul_right_cancel (b := c)
  apply Units.ext
  apply b.scalar_eq y
  have h := u.move g.val y
  rw [mem_stabilizer_iff.mp g.property,hc,map_smul,b.move,
    mem_stabilizer_iff.mp g.property,smul_smul,smul_smul,mul_comm (c : R)] at h
  exact h.symm

theorem characters (x : X) : (normalized b).character x = b.character x := by
  apply unchanged b
  intro y
  refine ⟨unit b y,?_⟩
  exact Basis.unitsSMul_apply y

end AdjustLines

end LieVertices

end
end CommutingLifts
