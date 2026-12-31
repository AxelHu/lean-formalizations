module

public import CommutingLifts.LieVerticesNormChangeSplit

/-!
# Generalized inverses and regular scalars under base change
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {A X : Type} [AddCommGroup A] [Module R A] [AddCommGroup X]
    [Module R X] [Module S X] [IsScalarTower R S X]
    {c : A →ₗ[R] X} (hc : IsBaseChange S c)

include hc in
/-- A generalized inverse passes through arbitrary scalar extension. -/
theorem inverse_base {F : End R A} {H : End S X} (hF : ∀ x, c (F x) = H (c x))
    (B : End R A) (hB : F * B * F = F) :
    H * hc.lift (c.comp B) * H = H := by
  apply hc.algHom_ext
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← hF,IsBaseChange.lift_eq,
    LinearMap.comp_apply,← hF]
  exact congrArg c (LinearMap.congr_fun hB x)

omit [Algebra R S] [Module R X] [IsScalarTower R S X] in
/-- In the quotient by a split image, a regular scalar remains regular.
In particular a multiple lying in the image already detects membership. -/
theorem mem_of_smul_mem {H B : End S X} (hB : H * B * H = H) {r : S}
    (hr : IsSMulRegular X r) {x : X} (hx : r • x ∈ H.range) : x ∈ H.range := by
  obtain ⟨y,hy⟩ := hx
  refine ⟨B x,hr ?_⟩
  change r • H (B x) = r • x
  rw [← map_smul,← map_smul,← hy]
  exact LinearMap.congr_fun hB y

include hc in
/-- The regularity assumption on the scalar ring suffices for a free source. -/
theorem regular_base [Free R A] {r : S} (hr : IsRegular r) : IsSMulRegular X r := by
  let _ : Free S X := Free.of_basis (((Free.chooseBasis R A).baseChange S).map hc.equiv)
  exact hr.smul_right_injective X

end
end CommutingLifts.LieVertices.NormChange
