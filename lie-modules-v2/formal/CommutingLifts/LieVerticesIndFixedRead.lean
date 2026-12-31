module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# Reading an invariant induced function on the quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T M : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup M] [Module R M] {V : Subgroup G} (σ : Representation R V M)
    (φ : G →* T) (hφ : Function.Surjective φ)

/-- The label on the image subgroup, with its actual quotient action. -/
abbrev down := deflate σ (φ.subgroupMap V) (φ.subgroupMap_surjective V)

@[simp] theorem down_move (v : V) (x : invariants σ (φ.subgroupMap V)) :
    (down σ φ (φ.subgroupMap V v) x).val = σ v x.val :=
  deflate_move σ (φ.subgroupMap V) (φ.subgroupMap_surjective V) v x

theorem equal_values (x : invariants (act σ) φ) {u v : G} (h : φ u = φ v) :
    x.val.val u = x.val.val v := by
  let k : φ.ker := ⟨v⁻¹*u,by rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]⟩
  have hx : x.val.val (v*k.val) = x.val.val v :=
    congrFun (congrArg Subtype.val (x.property k)) v
  simpa only [k,mul_inv_cancel_left] using hx

theorem fixed_value (x : invariants (act σ) φ) (g : G) :
    x.val.val g ∈ invariants σ (φ.subgroupMap V) := by
  intro k
  change σ k.val (x.val.val g) = x.val.val g
  rw [← x.val.property k.val]
  apply equal_values
  have hk : φ k.val.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp k.property)
  rw [map_mul,hk,one_mul]

def read (x : invariants (act σ) φ) (t : T) : invariants σ (φ.subgroupMap V) :=
  ⟨x.val.val (lift φ hφ t),fixed_value σ φ x _⟩

@[simp] theorem read_apply (x : invariants (act σ) φ) (g : G) :
    (read σ φ hφ x (φ g)).val = x.val.val g :=
  equal_values σ φ x (lift_eq φ hφ _)

theorem read_move (x : invariants (act σ) φ) (v : V.map φ) (t : T) :
    read σ φ hφ x (v.val*t) = down σ φ v (read σ φ hφ x t) := by
  obtain ⟨w,rfl⟩ := φ.subgroupMap_surjective V v
  obtain ⟨g,rfl⟩ := hφ t
  apply Subtype.ext
  change (read σ φ hφ x (φ w.val * φ g)).val = _
  rw [← map_mul,read_apply,down_move,read_apply]
  exact x.val.property w g

end
end CommutingLifts.LieVertices.IndFixed
