module

public import CommutingLifts.LieVerticesMapLiftImage
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# An isomorphism on the residue fields and an arbitrary integral lift
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {A B Ap Bp : Type} [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    {p : ℕ} [Fact p.Prime] [AddCommGroup Ap] [AddCommGroup Bp]
    [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    (ha : Extension (ZMod p) ap) (hb : Extension (ZMod p) bp)
    (u : Ap ≃ₗ[ZMod p] Bp) (v : A →ₗ[ℤ] B) (hv : ∀ x, u (ap x) = bp (v x))

include ha hv in
omit [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B] in
theorem onto_residue : Function.Surjective (bp.comp v.range.subtype) := by
  intro y
  obtain ⟨z,rfl⟩ := u.surjective y
  obtain ⟨x,rfl⟩ := surjective ha z
  exact ⟨⟨v x,x,rfl⟩,(hv x).symm⟩

include ha hb hv in
theorem regular : Function.Injective v ∧
    ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ ∀ y : B, k • y ∈ v.range := by
  obtain ⟨r,s⟩ := v.range.smithNormalForm (Free.chooseBasis ℤ B)
  have hz := onto_residue ha u v hv
  refine ⟨?_,image_full s hb hz⟩
  have he : finrank ℤ A = finrank ℤ B := ha.size.trans (u.finrank_eq.trans hb.size.symm)
  have hF : finrank ℤ v.range = finrank ℤ A := by
    rw [he,finrank_eq_card_basis s.bN,finrank_eq_card_basis s.bM,Fintype.card_fin,
      image_size s hb hz]
  let e := LinearEquiv.ofFinrankEq (R := ℤ) v.range A hF
  let F := e.toLinearMap.comp v.rangeRestrict
  have ho : Function.Surjective v.rangeRestrict := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hinj : Function.Injective F :=
    Module.End.injective_of_surjective ℤ A (f := F) (e.surjective.comp ho)
  exact fun _ _ hx => hinj (congrArg e (Subtype.ext hx))

end
end CommutingLifts.LieVertices.MapLift
