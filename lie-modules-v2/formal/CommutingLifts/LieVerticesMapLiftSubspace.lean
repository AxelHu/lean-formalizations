module

public import CommutingLifts.LieVerticesMapLiftSaturation

/-!
# Lifting inside a saturated system of integral linear equations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {A V W : Type} [AddCommGroup A] [Free ℤ A] [Module.Finite ℤ A]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    {L : Submodule ℤ A} {T : Submodule ℚ V} {q : A →ₗ[ℤ] V}
    (hq : Extension ℚ q) (hl : Saturated L) (h : ∀ x, x ∈ L ↔ q x ∈ T)

include hq hl in
theorem rational_extension :
    Extension ℚ (inside q (fun x => (h x).mp)) :=
  inside_extension hq hl _ (rational_rank hq h)

variable {K : Type} [Field K] [Module K W]
    {f : A →ₗ[ℤ] W} {S : Submodule K W} (hf : Extension K f) (hs : ∀ x, x ∈ L → f x ∈ S)

include hq hl hf h in
theorem subspace_extension (hd : finrank K S ≤ finrank ℚ T) :
    Extension K (inside f hs) :=
  inside_extension hf hl hs (hd.trans (rational_rank hq h))

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) W] {Sp : Submodule (ZMod p) W}

include hq hl h in
theorem lift_in (hp : Extension (ZMod p) f) (hi : ∀ x, x ∈ L → f x ∈ Sp)
    (hd : finrank (ZMod p) Sp ≤ finrank ℚ T) {y : W} (hy : y ∈ Sp) :
    ∃ x : A, x ∈ L ∧ f x = y := by
  obtain ⟨x,hx⟩ := surjective (subspace_extension hq hl h hp hi hd) ⟨y,hy⟩
  exact ⟨x.val,x.property,congrArg Subtype.val hx⟩

end
end CommutingLifts.LieVertices.MapLift
