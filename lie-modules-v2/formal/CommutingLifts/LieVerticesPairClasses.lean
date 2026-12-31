module
public import CommutingLifts.LieVerticesFibreDescent

/-!
# Classification with multiplicities at every fixed-point-free involution in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word.Frame

open Dynkin Actual Equiv

variable {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n} (F : Frame P z m)

open Module

variable {K ι : Type} [Field K] [CharP K 2] [Fintype ι] (d : Parts K (Sn n) (lie K n) ι)

local notation "A" => GroupRing K n
local notation "R" => GroupRing K m

theorem target_finite (K : Type) [Field K] : FiniteDimensional K (F.target K) := by
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let : FiniteDimensional K (MonoidAlgebra K (Weyl P)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  exact Module.Finite.of_injective ((F.target K).subtype.restrictScalars K)
    (F.target K).subtype_injective

include F in
/-- Repetitions are retained. The small decomposition consists of actual
    submodules of the smaller Lie ideal, not a list of abstract labels. -/
theorem pair_classes :
    ∃ (J : Type) (_ : Fintype J) (a : Parts K (Sn m) (lie K m) J)
      (b : a.Projects ≃ d.Occurs P), ∀ x y : a.Projects,
      Nonempty (a.summand x.val ≃ₗ[R] a.summand y.val) ↔
        Nonempty (d.summand (b x).val ≃ₗ[A] d.summand (b y).val) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let := F.target_finite K
  let c := F.comparison K
  obtain ⟨κ,fκ,⟨s⟩⟩ := c.refinement d
  let b := Model.descent F.quotient F.elementary (omegaElement K m) c d s
  exact ⟨Σ i, κ i,inferInstance,
    Model.small F.quotient F.elementary (omegaElement K m) c d s,b,
    Model.descent_same F.quotient F.elementary (omegaElement K m) c d s⟩

end Word.Frame

end LieVertices

end
end CommutingLifts
