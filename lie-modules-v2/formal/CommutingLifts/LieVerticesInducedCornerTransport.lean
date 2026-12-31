module

public import CommutingLifts.LieVerticesInducedCornerFrame

/-!
# Transport along the subgroup and independence of the lifts
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)

/-- Move the value at gh back to the fibre at g. -/
def transport (f : indSpace K P S) (g : G) (h : H) : S := A.σ h (f.val (g * h.val))

theorem transport_right (f : indSpace K P S) (g : G) (h : H) (p : P) :
    A.transport f g (h * Subgroup.inclusion A.le p) = A.transport f g h := by
  rw [transport, transport, Subgroup.coe_mul, Subgroup.coe_inclusion, ← mul_assoc,
    f.property, map_mul, mul_apply_eq_comp, A.extendsP, ← mul_smul, ← map_mul,
    mul_inv_cancel, map_one, one_smul]

theorem transport_eq (f : indSpace K P S) (g : G) {u v : H} (he : A.π u = A.π v) :
    A.transport f g u = A.transport f g v := by
  have h : A.π (v⁻¹ * u) = 1 := by
    rw [map_mul, map_inv, he, inv_mul_cancel]
  let p : P := ⟨(v⁻¹ * u).val, (A.ker _).mp h⟩
  have hp : Subgroup.inclusion A.le p = v⁻¹ * u := rfl
  have huv : v * Subgroup.inclusion A.le p = u := by rw [hp, mul_inv_cancel_left]
  exact (congrArg (A.transport f g) huv.symm).trans (A.transport_right f g v p)

theorem transport_move (f : indSpace K P S) (g : G) (h : H) (d : D) :
    A.σ h (A.transport f (g * h.val) (A.l d)) = A.transport f g (A.l (A.π h * d)) := by
  have hπ : A.π (h * A.l d) = A.π (A.l (A.π h * d)) := by
    rw [map_mul, A.lift_eq, A.lift_eq]
  rw [← A.transport_eq f g hπ, transport, transport, map_mul,
    mul_apply_eq_comp, Subgroup.coe_mul, mul_assoc]

theorem transport_shift (z : G) (f : indSpace K P S) (g : G) (h : H) :
    A.transport (shift z f) g h = A.transport f (z⁻¹ * g) h := by
  change A.σ h (f.val (z⁻¹ * (g * h.val))) = A.σ h (f.val (z⁻¹ * g * h.val))
  rw [mul_assoc]

/-- A chosen lift may be replaced term by term by any other lift. -/
theorem transport_lift (f : indSpace K P S) (g : G) (d : D) (h : H) (he : A.π h = d) :
    A.transport f g (A.l d) = A.σ h (f.val (g * h.val)) :=
  A.transport_eq f g ((A.lift_eq d).trans he.symm)

end Data

end
end CommutingLifts.LieVertices.InducedCorner
