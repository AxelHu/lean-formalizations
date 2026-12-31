module

public import CommutingLifts.LieVerticesIndFixedRead

/-!
# Kernel invariants commute with induction along a surjection
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T M : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup M] [Module R M] {V : Subgroup G} (σ : Representation R V M)
    (φ : G →* T) (hφ : Function.Surjective φ)

def pull (x : induced (down σ φ)) : invariants (act σ) φ := by
  refine ⟨⟨fun g => (x.val (φ g)).val,?_⟩,?_⟩
  · intro v g
    change (x.val (φ (v.val*g))).val = σ v (x.val (φ g)).val
    rw [map_mul]
    exact (congrArg Subtype.val (x.property (φ.subgroupMap V v) (φ g))).trans
      (down_move σ φ v _)
  intro k
  apply Subtype.ext
  funext g
  change (x.val (φ (g*k.val))).val = (x.val (φ g)).val
  rw [map_mul,MonoidHom.mem_ker.mp k.property,mul_one]

/-- Neither finite index nor invertibility of a group order is needed. -/
def induction : invariants (act σ) φ ≃ₗ[R] induced (down σ φ) where
  toFun x := ⟨read σ φ hφ x, read_move σ φ hφ x⟩
  invFun := pull σ φ
  left_inv x := Subtype.ext (Subtype.ext (funext (read_apply σ φ hφ x)))
  right_inv y := by
    apply Subtype.ext
    funext t
    obtain ⟨g,rfl⟩ := hφ t
    exact Subtype.ext (read_apply σ φ hφ (pull σ φ y) g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem induction_apply (x : invariants (act σ) φ) (g : G) :
    ((induction σ φ hφ x).val (φ g)).val = x.val.val g :=
  read_apply σ φ hφ x g

@[simp] theorem induction_symm (x : induced (down σ φ)) (g : G) :
    ((induction σ φ hφ).symm x).val.val g = (x.val (φ g)).val := rfl

theorem induction_move (t : T) (x : invariants (act σ) φ) :
    induction σ φ hφ (deflate (act σ) φ hφ t x) =
      act (down σ φ) t (induction σ φ hφ x) := by
  obtain ⟨h,rfl⟩ := hφ t
  apply Subtype.ext
  funext u
  obtain ⟨g,rfl⟩ := hφ u
  apply Subtype.ext
  change ((induction σ φ hφ _).val (φ g)).val =
    ((induction σ φ hφ x).val (φ g * φ h)).val
  rw [induction_apply,deflate_move,← map_mul,induction_apply]
  rfl

theorem induction_hom : (induction σ φ hφ).toLinearMap ∈
    MapLift.hom (A := ↥(invariants (act σ) φ)) (B := ↥(induced (down σ φ)))
      (deflate (act σ) φ hφ) (act (down σ φ)) := induction_move σ φ hφ

end
end CommutingLifts.LieVertices.IndFixed
