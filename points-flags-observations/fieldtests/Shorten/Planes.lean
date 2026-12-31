import Shorten.Exterior

/-! # Upper triangular changes and equality of ordinary subspaces -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Equality

open Matrix
variable {d : ℕ} {P Q : Frame d}

theorem flag_iff : flag P = flag Q ↔ Typical.Upper (Q⁻¹ * P : Frame d).val := by
  refine ⟨fun h ↦ ?_, flag_upper⟩
  have aux (j : Fin d) : ∀ i, j < i → (Q⁻¹ * P : Frame d).val i j = 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro i hij
      by_contra hn
      obtain ⟨t,ht,hp⟩ := replaces_nonzero hij ih (pivot h j) hn
      exact hp (sparse h j t ht)
  exact fun i j hij ↦ aux j i hij

end Equality

section Planes

open Matrix
variable {d : ℕ} {P Q : Frame d}

def plane (P : Frame d) (j : Fin d) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (P.val.col '' Iic j)

lemma column_mem (P : Frame d) {k j} (hk : k ≤ j) : P.val.col k ∈ plane P j :=
  Submodule.subset_span ⟨k,hk,rfl⟩

lemma plane_le (h : Typical.Upper (Q⁻¹ * P : Frame d).val) (j : Fin d) :
    plane P j ≤ plane Q j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  change P.val.col k ∈ plane Q j
  let T := (Q⁻¹ * P : Frame d)
  have he : P.val.col k = ∑ i, T.val i k • Q.val.col i := by
    funext b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change P.val b k = ∑ i, T.val i k * Q.val b i
    calc
      _ = (Q.val * T.val) b k := by rw [← Units.val_mul,show Q*T=P from mul_inv_cancel_left _ _]
      _ = _ := by simp only [mul_apply,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ≤ j
  · exact Submodule.smul_mem _ _ (column_mem Q hi)
  have hi' : k < i := lt_of_le_of_lt (mem_Iic.mp hk) (lt_of_not_ge hi)
  rw [show T.val i k = 0 from h i k hi',zero_smul]
  exact Submodule.zero_mem _

lemma vanishing {i j : Fin d} (hij : j < i) {x : Fin d → ℝ} (hx : x ∈ plane Q j) :
    ((Q⁻¹).val *ᵥ x) i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,hk,rfl⟩ := hy
    rw [← mulVec_single_one,mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,
      one_mulVec,Pi.single_eq_of_ne (lt_of_le_of_lt (mem_Iic.mp hk) hij).ne']
  | zero => rw [mulVec_zero]; rfl
  | add x y _ _ ih ih' => rw [mulVec_add,Pi.add_apply,ih,ih',zero_add]
  | smul a x _ ih => rw [mulVec_smul,Pi.smul_apply,ih,smul_zero]

theorem flag_planes : flag P = flag Q ↔ ∀ j, plane P j = plane Q j := by
  constructor
  · intro h j
    exact le_antisymm (plane_le (flag_iff.mp h) j) (plane_le (flag_iff.mp h.symm) j)
  intro h
  apply flag_upper
  intro i j hij
  have ht : P.val.col j ∈ plane Q j := by rw [← h j]; exact column_mem P le_rfl
  exact vanishing hij ht

end Planes

end Shorten
end
