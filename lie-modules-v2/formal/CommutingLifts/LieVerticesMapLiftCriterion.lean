module

public import CommutingLifts.LieVerticesMapLiftLocalMaps

/-!
# The exact obstruction to equivariant lifting in terms of Hom dimensions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {G A B Aq Bq Ap Bp : Type}
    [Group G] [AddCommGroup A] [AddCommGroup B]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    [AddCommGroup Aq] [Module ℚ Aq] [AddCommGroup Bq] [Module ℚ Bq]
    [AddCommGroup Ap] [AddCommGroup Bp]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
    {ρq : Representation ℚ G Aq} {σq : Representation ℚ G Bq}
    {aq : A →ₗ[ℤ] Aq} {bq : B →ₗ[ℤ] Bq} {ap : A →ₗ[ℤ] Ap} {bp : B →ₗ[ℤ] Bp}
    (haq : Change ρ ρq aq) (hbq : Change σ σq bq)


section
variable {K : Type} [Field K] [Module K Ap] [Module K Bp]
    {τ : Representation K G Ap} {υ : Representation K G Bp}
    (ha : Change ρ τ ap) (hb : Change σ υ bp)

include haq hbq ha hb in
/-- Passing from characteristic zero to a field never decreases the Hom dimension. -/
theorem hom_lower : finrank ℚ (hom ρq σq) ≤ finrank K (hom τ υ) := by
  let := finite ha.toExtension
  let := finite hb.toExtension
  have he := rank_span (extension_maps ha.toExtension hb.toExtension)
    (saturated ρ σ) (maps_hom ha hb)
  rw [← (extension_rational_hom haq hbq).size,← he]
  exact Submodule.finrank_le _

end
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    {ρp : Representation (ZMod p) G Ap} {σp : Representation (ZMod p) G Bp}
    (hap : Change ρ ρp ap) (hbp : Change σ σp bp)

include haq hbq hap hbp in
/-- The prescribed dimension inequality is necessary and sufficient, and in that
case both Hom dimensions equal the rank of the integral Hom lattice. -/
theorem lift_iff :
    (∀ u : Ap →ₗ[ZMod p] Bp, u ∈ hom ρp σp →
      ∃ v : A →ₗ[ℤ] B, v ∈ hom ρ σ ∧ ∀ x, u (ap x) = bp (v x)) ↔
    finrank (ZMod p) (hom ρp σp) = finrank ℚ (hom ρq σq) := by
  refine ⟨fun h => le_antisymm ?_ (hom_lower haq hbq hap hbp),
    fun hd => lift haq hbq hap hbp hd.le⟩
  rw [← (extension_rational_hom haq hbq).size]
  apply rank_upper (inside (maps hap.toExtension bp) (maps_hom hap hbp))
  intro u _
  obtain ⟨v,hv,he⟩ := h u.val u.property
  exact Submodule.subset_span ⟨⟨v,hv⟩,Subtype.ext (maps_unique hap.toExtension bp v u.val he).symm⟩

end
end CommutingLifts.LieVertices.MapLift
