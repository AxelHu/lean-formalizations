import Infinity.Contraction
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A nonzero equivariant map into the directions from any invariant complement -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity

section Hyperplane

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

/-- Linear part of the affine chart with distinguished coordinate t. -/
def directions (t : I) : Submodule ℝ (I → ℝ) :=
  LinearMap.ker (LinearMap.proj t)

def split (n : ℕ) (t : I) := jet n (coord t) (coord t)

/-- The subspace of exterior vectors supported entirely at infinity. -/
def far (n : ℕ) (t : I) : Submodule ℝ (Grade I n → ℝ) :=
  LinearMap.ker (split n t).mulVecLin

omit [Fintype I] [LinearOrder I] in
theorem mem_directions (t : I) (x : I → ℝ) : x ∈ directions t ↔ x t = 0 := Iff.rfl

theorem mem_far (t : I) (x : Grade I n → ℝ) :
    x ∈ far n t ↔ split n t *ᵥ x = 0 := Iff.rfl

theorem dot (t : I) (x : I → ℝ) : coord t ⬝ᵥ x = x t := by simp [coord]

theorem read_row (t : I) (M : Square I) (h : coord t ᵥ* M = coord t) (x : I → ℝ) :
    (M *ᵥ x) t = x t := by rw [← dot t (M *ᵥ x),dotProduct_mulVec,h,dot]

theorem split_left (n : ℕ) (t : I) (x : I → ℝ) :
    split n t * jet n x (coord t) = x t • split n t := by
  rw [split,same_row,dot]

theorem split_right (n : ℕ) (t : I) (x : I → ℝ) :
    jet n x (coord t) * split n t = jet n x (coord t) := by
  rw [split,same_row,dot,at_coord,if_pos rfl,one_smul]

theorem split_idem (n : ℕ) (t : I) :
    split n t * split n t = split n t := split_right n t (coord t)

theorem far_invariant {t : I} {M : Square I} (h : coord t ᵥ* M = coord t)
    {x : Grade I n → ℝ} (hx : x ∈ far n t) : compound n M *ᵥ x ∈ far n t := by
  have hc : (M *ᵥ coord t) t = 1 := by rw [read_row t M h,at_coord,if_pos rfl]
  have hq := intertwine n M (coord t) (coord t)
  rw [h] at hq
  have hall := congrArg (fun A => split n t * A) hq
  dsimp only at hall
  rw [← mul_assoc,split_left,hc,one_smul] at hall
  rw [mem_far,mulVec_mulVec,hall,← mulVec_mulVec,← mulVec_mulVec]
  change _ *ᵥ (_ *ᵥ (split n t *ᵥ x)) = _
  rw [(mem_far t x).mp hx,mulVec_zero,mulVec_zero]

end Hyperplane

section Projection

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

def projector (h : IsCompl W (far n t)) : Square (Grade I n) :=
  LinearMap.toMatrix' (Submodule.IsCompl.projection h)

theorem project (h : IsCompl W (far n t)) (x : Grade I n → ℝ) :
    projector h *ᵥ x = Submodule.IsCompl.projection h x :=
  LinearMap.toMatrix'_mulVec _ _

theorem difference (h : IsCompl W (far n t)) (x : Grade I n → ℝ) :
    x - projector h *ᵥ x ∈ far n t := by
  rw [project,← Submodule.IsCompl.projection_eq_self_sub_projection h]
  exact Submodule.IsCompl.projection_apply_mem _ _

theorem split_project (h : IsCompl W (far n t)) :
    split n t * projector h = split n t := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have hx := (mem_far t _).mp (difference h (Pi.single i 1))
  rw [mulVec_sub,sub_eq_zero, mulVec_mulVec] at hx
  exact hx.symm

theorem project_split (h : IsCompl W (far n t)) :
    projector h * split n t = projector h := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,project,project,← sub_eq_zero,← map_sub]
  apply (Submodule.IsCompl.projection_apply_eq_zero_iff h).mpr
  rw [mem_far,mulVec_sub,mulVec_mulVec,split_idem,sub_self]

theorem project_intertwine {M : Square I} {W' : Submodule ℝ (Grade I n → ℝ)}
    (h : IsCompl W (far n t)) (h' : IsCompl W' (far n t))
    (hm : coord t ᵥ* M = coord t) (hw : ∀ v ∈ W, compound n M *ᵥ v ∈ W') :
    projector h' * compound n M = compound n M * projector h := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : Grade I n → ℝ := Pi.single i 1
  have hy := hw (projector h *ᵥ x) (by rw [project]; exact Submodule.IsCompl.projection_apply_mem _ _)
  have he := far_invariant hm (difference h x)
  rw [mulVec_sub] at he
  have h₀ := (Submodule.IsCompl.projection_apply_eq_zero_iff h').mpr he
  rw [map_sub,sub_eq_zero] at h₀
  rw [← mulVec_mulVec,← mulVec_mulVec,project,h₀]
  exact Submodule.IsCompl.projection_apply_left h' ⟨_,hy⟩

end Projection

section Defect

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

theorem nonzero_trace (h : IsCompl W (far n t)) {v : Grade I n → ℝ}
    (hv : v ∉ far n t) : 0 < trace (projector h) := by
  have he : ∃ s : Grade I n, t ∈ s.val := by
    by_contra! hn
    have hz : split n t = 0 := by
      rw [split,axis]
      simp [hn]
    apply hv
    rw [mem_far,hz,zero_mulVec]
  obtain ⟨s,hs⟩ := he
  rw [← project_split h,trace_mul_comm,split_project h,split,axis,trace_diagonal]
  apply Finset.sum_pos'
  · intro a _
    split_ifs <;> norm_num
  exact ⟨s,Finset.mem_univ _,by simp [hs]⟩

/-- Subtract the action on the one-dimensional quotient. -/
def defect (h : IsCompl W (far n t)) : Module.End ℝ (I → ℝ) :=
  contraction (projector h) - trace (projector h) • LinearMap.id

theorem defect_into (h : IsCompl W (far n t)) (x : I → ℝ) :
    defect h x ∈ directions t := by
  have he : projector h * jet n x (coord t) = x t • projector h := by
    conv_lhs => lhs; rw [← project_split h]
    rw [mul_assoc,split_left,Matrix.mul_smul,project_split h]
  change trace (projector h * jet n x (coord t)) - trace (projector h) * x t = 0
  rw [he,trace_smul,smul_eq_mul,mul_comm,sub_self]

theorem projector_trace (h : IsCompl W (far n t)) :
    trace (projector h) = trace (split n t) := by
  rw [← project_split h,trace_mul_comm,split_project]

theorem defect_natural {P : Basis I} {W' : Submodule ℝ (Grade I n → ℝ)}
    (h : IsCompl W (far n t)) (h' : IsCompl W' (far n t))
    (hm : coord t ᵥ* P.val = coord t) (hw : ∀ v ∈ W, compound n P.val *ᵥ v ∈ W')
    (x : I → ℝ) : defect h' (P.val *ᵥ x) = P.val *ᵥ defect h x := by
  simp only [defect,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    natural _ _ P (project_intertwine h h' hm hw),mulVec_sub,Matrix.mulVec_smul,projector_trace]

theorem defect_nontrivial (h : IsCompl W (far n t)) (hn : n < Fintype.card I)
    {v : Grade I n → ℝ} (hv : v ∉ far n t) :
    ¬ ∀ x ∈ directions t, defect h x = 0 := by
  intro hz
  have hh (i : I) : contraction (projector h) (coord i) i = trace (projector h) := by
    by_cases hi : i = t
    · subst i
      have hf : defect h (coord t) t = 0 := defect_into h _
      simpa [defect,at_coord,sub_eq_zero] using hf
    have he := congrFun (hz (coord i) (by rw [mem_directions,at_coord,if_neg (Ne.symm hi)])) i
    simpa [defect,at_coord,sub_eq_zero] using he
  have hq := diagonal_sum (projector h)
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hq
  exact (mul_lt_mul_of_pos_right (by exact_mod_cast hn : (n:ℝ) < Fintype.card I)
    (nonzero_trace h hv)).ne hq.symm

end Defect

end LocalTest.Masked.Infinity
end
