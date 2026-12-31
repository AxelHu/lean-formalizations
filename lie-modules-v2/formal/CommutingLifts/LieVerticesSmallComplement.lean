module

public import CommutingLifts.LieVerticesSmallPieces
public import CommutingLifts.LieVerticesProjectiveEmbed

/-!
# Complementarity of the selected ranges

Summing complementary families of projectors produces an actual
internal direct sum. The projective-free piece is indecomposable
exactly when there is one nonprojective occurrence.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module

namespace Selected

variable {K G M ι : Type} [Field K] [Group G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] (d : Parts K G M ι)

local notation "A" => MonoidAlgebra K G


theorem complementary_cuts : cut d (good d) + cut d (bad d) = 1 := by
  unfold cut good bad
  rw [← map_add,sum_filter_add_sum_filter_not,d.total,map_one]

theorem complementary : IsCompl (projectivePart d) (projectiveFreePart d) := by
  let f := cut d (good d)
  let g := cut d (bad d)
  have hf : f * f = f := (cut_idem d (good d)).eq
  have hfg : f + g = 1 := complementary_cuts d
  have hz : f * g = 0 := by
    rw [show g = 1 - f from eq_sub_of_add_eq' hfg,mul_sub,mul_one,hf,sub_self]
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · rintro x ⟨a,ha⟩ ⟨b,hb⟩
    change f a = x at ha
    change g b = x at hb
    have hh : f x = x := by rw [← ha]; exact LinearMap.congr_fun hf a
    rw [← hh,← hb]
    exact LinearMap.congr_fun hz b
  · apply Submodule.eq_top_iff'.mpr
    intro x
    exact Submodule.mem_sup.mpr ⟨f x,⟨x,rfl⟩,g x,⟨x,rfl⟩,LinearMap.congr_fun hfg x⟩

theorem selected_decomposition [Fintype G] [FiniteDimensional K M] :
    IsCompl (projectivePart d) (projectiveFreePart d) ∧
    Projective A (projectivePart d) ∧
    (∀ U : Submodule A (projectiveFreePart d), Projective A U → ¬Nontrivial U) ∧
    (Indecomposable A (projectiveFreePart d) ↔ Fintype.card (Nonprojects d) = 1) := by
  refine ⟨complementary d,projective d,?_,projectiveFreePart_iff d⟩
  intro U hp
  obtain ⟨r,hr⟩ := projective_split (K := K) (G := G) (M := U) (N := projectiveFreePart d)
    U.subtype U.subtype_injective hp
  exact projective_free d (U := U) ⟨U.subtype,r,hr⟩ hp

end Selected

end
end CommutingLifts.LieVertices.Small
