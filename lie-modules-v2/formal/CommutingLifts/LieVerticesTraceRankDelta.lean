module

public import CommutingLifts.LieVerticesTraceRankIndependent

/-!
# A nonzero norm in an actual induced summand with trivial vertex
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Actual MonoidAlgebra

variable {K G U W : Type} [Field K] [Group G] [Fintype G]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    {V : Subgroup G} [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K V) W]
    [IsScalarTower K (MonoidAlgebra K V) W]

/-- Every nonzero module induced from the trivial subgroup has nonzero norm.
Take an actual delta function in its induced-function model. -/
theorem whole_norm [Nontrivial U] (h : Marks.Whole K V U W) (hv : Nat.card V = 1) :
    ∃ x : U, (∑ g : G, of K G g • x) ≠ 0 := by
  obtain ⟨e,he⟩ := h
  obtain ⟨w,hw⟩ : ∃ w : W, w ≠ 0 := by
    by_contra! hz
    obtain ⟨u,hu⟩ := exists_ne (0 : U)
    apply hu
    apply e.injective
    rw [map_zero]
    exact Subtype.ext (funext fun g => hz _)
  have hV : (⊥ : Subgroup G) = V :=
    Subgroup.eq_of_le_of_card_ge bot_le (by rw [hv,Subgroup.card_bot])
  let v : indSpace K V W := ⟨fun g => if g = 1 then w else 0,by
    intro g a
    have ha : a = 1 := Subtype.ext (Subgroup.mem_bot.mp (hV.symm ▸ a.property))
    rw [ha,inv_one,map_one,one_smul,Subgroup.coe_one,mul_one]⟩
  refine ⟨e.symm v,fun hh => hw ?_⟩
  have hsum := congrArg e hh
  rw [map_sum,map_zero] at hsum
  simp only [he,e.apply_symm_apply] at hsum
  let f := (LinearMap.proj (1:G)).comp (indSpace K V W).subtype
  have heval := congrArg f hsum
  rw [map_sum,map_zero] at heval
  change ∑ g : G, (if g⁻¹ * 1 = 1 then w else 0) = (0 : W) at heval
  simpa using heval

end
end CommutingLifts.LieVertices.TraceRank
