import MahlerCurves.Change
import Mathlib.Algebra.Module.ZLattice.Basic

/-! The squared covolume of a discrete subgroup in its own span.
All basis comparisons are over the integers. -/

noncomputable section
namespace MahlerCurves
open Module Submodule
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {L K : Submodule ℤ E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem discrete_down (h : L ≤ K) [DiscreteTopology K] : DiscreteTopology L :=
  DiscreteTopology.of_continuous_injective
    (continuous_subtype_val.subtype_mk (fun x : L => h x.2)) (inclusion_injective h)

abbrev hull (L : Submodule ℤ E) := span ℝ (L : Set E)
abbrev rk (L : Submodule ℤ E) := finrank ℤ L

theorem hull_rank (L : Submodule ℤ E) [DiscreteTopology L] :
    finrank ℝ (hull L) = rk L := by
  have hd : DiscreteTopology (span ℤ (L : Set E)) := by rw [L.span_eq]; infer_instance
  have h := Real.finrank_eq_int_finrank_of_discrete hd
  unfold Set.finrank at h
  rw [L.span_eq] at h
  exact h

theorem rank_le (L : Submodule ℤ E) [DiscreteTopology L] :
    rk L ≤ finrank ℝ E := (hull_rank L).symm.le.trans (hull L).finrank_le

def rows (b : Basis ι ℤ L) : ι → E := L.subtype ∘ b

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] in
theorem rows_mem (b : Basis ι ℤ L) (i : ι) : rows b i ∈ L := (b i).property

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] in
theorem rows_span (b : Basis ι ℤ L) : span ℤ (Set.range (rows b)) = L := by
  rw [rows,Set.range_comp,← map_span,b.span_eq,Submodule.map_top,range_subtype]

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem real_rows_span (b : Basis ι ℤ L) : span ℝ (Set.range (rows b)) = hull L := by
  rw [← span_span_of_tower ℤ ℝ, rows_span]

theorem rows_independent [DiscreteTopology L] (b : Basis ι ℤ L) :
    LinearIndependent ℝ (rows b) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, real_rows_span,
    hull_rank, rk,finrank_eq_card_basis b]

theorem basis_vol [DiscreteTopology L] (b : Basis ι ℤ L) (c : Basis κ ℤ L) :
    sqVol (rows b) = sqVol (rows c) := by
  classical
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans
    (finrank_eq_card_basis c))
  rw [← sqVol_reindex (rows c) e]
  have he : span ℤ (Set.range (rows c ∘ e)) = L := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, rows_span]
  apply le_antisymm
  · apply integral_change _ (sqVol_pos ((rows_independent c).comp e e.injective))
    intro i
    rw [rows_span]
    exact rows_mem _ _
  · apply integral_change _ (sqVol_pos (rows_independent b))
    intro i
    rw [he]
    exact rows_mem _ _

open scoped Classical in
def disc (L : Submodule ℤ E) : ℝ :=
  if _h : DiscreteTopology L then
    sqVol (rows (Module.finBasis ℤ L))
  else 0

theorem disc_eq [DiscreteTopology L] (b : Basis ι ℤ L) :
    disc L = sqVol (rows b) := by
  unfold disc
  rw [dif_pos (inferInstance : DiscreteTopology L)]
  exact basis_vol _ _

theorem disc_pos (L : Submodule ℤ E) [DiscreteTopology L] : 0 < disc L := by
  rw [disc_eq (Module.finBasis ℤ L)]
  exact sqVol_pos (rows_independent _)

theorem disc_frame (v : ι → E) [DiscreteTopology L]
    (hs : span ℤ (Set.range v) = L) (hi : LinearIndependent ℝ v) :
    disc L = sqVol v ∧ rk L = Fintype.card ι := by
  have hz : LinearIndependent ℤ v :=
    hi.restrict_scalars (by intro a b h; simpa using h)
  have hc : rk L = Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,hs] at hz
    exact hz.symm
  refine ⟨?_,hc⟩
  let b := (Module.finBasis ℤ L).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hc) : Fin (rk L) ≃ ι)
  rw [disc_eq b]
  apply le_antisymm
  · apply integral_change _ (sqVol_pos hi)
    intro i
    rw [rows_span,← hs]
    exact subset_span (Set.mem_range_self _)
  · apply integral_change _ (sqVol_pos (rows_independent b))
    intro i
    rw [hs]
    exact rows_mem b i

end MahlerCurves
