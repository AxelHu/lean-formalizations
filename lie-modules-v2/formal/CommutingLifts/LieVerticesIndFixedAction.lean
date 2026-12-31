module

public import CommutingLifts.LieVerticesMapInduceBaseCopies

/-!
# The quotient action on the actual kernel-invariant submodule
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T A : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T) (hφ : Function.Surjective φ)

abbrev invariants := fixed (Norms.sub ρ φ.ker)

def lift (t : T) := (hφ t).choose

@[simp] theorem lift_eq (t : T) : φ (lift φ hφ t) = t := (hφ t).choose_spec

theorem fixed_congr (x : invariants ρ φ) {u v : G} (h : φ u = φ v) :
    ρ u x.val = ρ v x.val := by
  let k : φ.ker := ⟨v⁻¹*u,by rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]⟩
  have he : u = v*k.val := by simp [k]
  have hx : ρ k.val x.val = x.val := x.property k
  rw [he,map_mul,mul_apply_eq_comp,hx]

theorem stable (g : G) (x : invariants ρ φ) : ρ g x.val ∈ invariants ρ φ := by
  intro k
  change ρ k.val (ρ g x.val) = _
  rw [← mul_apply_eq_comp,← map_mul]
  apply fixed_congr
  rw [map_mul,MonoidHom.mem_ker.mp k.property,one_mul]

def deflate : Representation R T (invariants ρ φ) where
  toFun t := {
    toFun x := ⟨ρ (lift φ hφ t) x.val,stable ρ φ _ _⟩
    map_add' _ _ := Subtype.ext (map_add _ _ _)
    map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (lift φ hφ 1) x.val = x.val
    exact x.property (⟨_,MonoidHom.mem_ker.mpr (lift_eq φ hφ 1)⟩ : φ.ker)
  map_mul' t u := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (lift φ hφ (t*u)) x.val = ρ (lift φ hφ t) (ρ (lift φ hφ u) x.val)
    rw [← mul_apply_eq_comp,← map_mul]
    apply fixed_congr
    rw [map_mul,lift_eq,lift_eq,lift_eq]

@[simp] theorem deflate_move (g : G) (x : invariants ρ φ) :
    (deflate ρ φ hφ (φ g) x).val = ρ g x.val :=
  fixed_congr ρ φ x (lift_eq φ hφ _)

end
end CommutingLifts.LieVertices.IndFixed
