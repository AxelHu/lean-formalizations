module

public import CommutingLifts.LieVerticesSmithSaturation

/-!
# An integral inverse on the image, up to a scalar

Over a PID, a bound on the saturation of a square map F is
equivalent to the existence of B with F B F = k F. The proof
constructs B on a Smith basis of the ambient lattice. This
formulation is useful for transposition and for norm duality.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Submodule

variable {M R ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [IsDomain R] {F : End R M} {k : R}

theorem scaled_inverse [IsPrincipalIdealRing R] [Fintype ι] (b : Basis ι R M)
    (h : ∀ (x : M) (d : R), d ≠ 0 → d • x ∈ F.range → k • x ∈ F.range) :
    ∃ B : End R M, F * B * F = k • F := by
  obtain ⟨r,s⟩ := F.range.smithNormalForm b
  have hy (j : ι) : ∃ y : M, k • s.bM j ∈ F.range → F y = k • s.bM j := by
    by_cases hj : k • s.bM j ∈ F.range
    · obtain ⟨y,he⟩ := hj
      exact ⟨y,fun _ => he⟩
    · exact ⟨0,fun he => (hj he).elim⟩
  choose y hy using hy
  let B := s.bM.constr R y
  have hb (i : Fin r) : F (B (s.bM (s.f i))) = k • s.bM (s.f i) := by
    unfold B
    rw [Basis.constr_basis]
    apply hy
    apply h _ (s.a i)
    · intro hi
      have hv := s.snf i
      rw [hi,zero_smul] at hv
      exact s.bN.ne_zero i (Subtype.ext hv)
    rw [← s.snf]
    exact (s.bN i).property
  have he : (F.comp B).comp F.range.subtype = k • F.range.subtype := by
    apply s.bN.ext
    intro i
    change F (B (s.bN i).val) = k • (s.bN i).val
    rw [s.snf,map_smul,map_smul,hb,smul_comm]
  refine ⟨B,LinearMap.ext ?_⟩
  intro x
  exact LinearMap.congr_fun he (⟨F x,x,rfl⟩ : F.range)

theorem bound_of_inverse [IsTorsionFree R M] {B : End R M} (h : F * B * F = k • F)
    (x : M) (d : R) (hd : d ≠ 0) (hx : d • x ∈ F.range) : k • x ∈ F.range := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨B x,smul_right_injective M hd ?_⟩
  have he : F (B (F z)) = k • F z := LinearMap.congr_fun h z
  rw [hz,map_smul,map_smul,smul_comm k] at he
  exact he

end
end CommutingLifts.LieVertices.Smith
