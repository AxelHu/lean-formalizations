import Infinity.Affine

/-! # The centre of an arbitrary complement at infinity -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity

section Orthogonal

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

/-- The height projector commutes with every rank-one increment
supported in the direction block. -/
theorem tangent {i : I} (hi : i ≠ t) {x : I → ℝ} (hx : x ∈ directions t) :
    split n t * jet n x (coord i) = jet n x (coord i) * split n t := by
  let A := vecMulVec (coord t) (coord t)
  let B := vecMulVec x (coord i)
  have h₁ : A * B = 0 := by
    unfold A B
    rw [vecMulVec_mul_vecMulVec,dot,(mem_directions t x).mp hx,zero_smul]
    simp
  have h₂ : B * A = 0 := by
    unfold A B
    rw [vecMulVec_mul_vecMulVec,dot,at_coord,if_neg hi,zero_smul]
    simp
  have h : (1 + A) * (1 + B) = (1 + B) * (1 + A) := by
    rw [mul_add,mul_one,add_mul,one_mul,h₁,mul_add,mul_one,add_mul,one_mul,h₂]
    abel
  change (compound n (1+A) - 1) * (compound n (1+B) - 1) =
    (compound n (1+B) - 1) * (compound n (1+A) - 1)
  have eq := congrArg (compound n) h
  rw [compound_mul,compound_mul] at eq
  simp only [sub_mul,mul_sub,mul_one,one_mul,eq]
  abel

theorem tangent_trace (h : IsCompl W (far n t)) {i : I} (hi : i ≠ t)
    {x : I → ℝ} (hx : x ∈ directions t) :
    contraction (projector h) x i = trace (split n t * jet n x (coord i)) := by
  change trace (projector h * jet n x (coord i)) = _
  conv_lhs => arg 1; lhs; rw [← project_split h]
  rw [mul_assoc,tangent hi hx,← mul_assoc,trace_mul_cycle,split_project]
  exact trace_mul_comm _ _

end Orthogonal

section Missing

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

/-- Count the grade coordinates containing the height but missing
one specified direction. This is positive in every proper degree. -/
def missing (n : ℕ) (t i : I) : ℝ :=
  ∑ s : Grade I n, if t ∈ s.val ∧ i ∉ s.val then (1:ℝ) else 0

theorem positive (hn : 0 < n) (hd : n < Fintype.card I) {i : I} (hi : i ≠ t) :
    0 < missing n t i := by
  have he : ({t} : Finset I) ⊆ Finset.univ.erase i := by simp [Ne.symm hi]
  have hc : n ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨s,hs,he',hc'⟩ := Finset.exists_subsuperset_card_eq he (by simpa using hn) hc
  let r : Grade I n := ⟨s,hc'⟩
  have ht : t ∈ r.val := hs (Finset.mem_singleton_self _)
  have ha : i ∉ r.val := fun h => Finset.notMem_erase _ _ (he' h)
  apply Finset.sum_pos'
  · intro x _
    split_ifs <;> norm_num
  exact ⟨r,Finset.mem_univ _,by simp [ht,ha]⟩

theorem defect_entry (h : IsCompl W (far n t)) {i : I} (hi : i ≠ t)
    {x : I → ℝ} (hx : x ∈ directions t) :
    defect h x i = -(missing n t i * x i) := by
  change contraction (projector h) x i - trace (projector h) * x i = _
  rw [tangent_trace h hi hx,projector_trace,split,axis,trace_diagonal,trace,Finset.sum_mul,
    ← Finset.sum_sub_distrib,missing,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [diag_apply,diagonal_mul,jet_diagonal]
  by_cases ht : t ∈ s.val <;> by_cases hj : i ∈ s.val <;> simp [ht,hj]

theorem defect_kernel (h : IsCompl W (far n t)) (hn : 0 < n) (hd : n < Fintype.card I)
    {x : I → ℝ} (hx : x ∈ directions t) (hk : defect h x = 0) : x = 0 := by
  funext i
  by_cases hi : i = t
  · subst i
    exact hx
  have h₀ := congrFun hk i
  rw [defect_entry h hi hx,Pi.zero_apply,neg_eq_zero] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (positive hn hd hi).ne'

end Missing

section Centre

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

/-- Every complement, invariant or not, has a canonical affine point.
Existence and uniqueness hold in each proper, positive degree. -/
theorem one_centre (h : IsCompl W (far n t)) (hn : 0 < n) (hd : n < Fintype.card I) :
    ∃! x : I → ℝ, x t = 1 ∧ defect h x = 0 := by
  let H := directions t
  let D := defect h
  let f : Module.End ℝ H := D.restrict (fun x _ => defect_into h x)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact defect_kernel h hn hd (H.sub_mem x.property y.property) (by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val hxy)
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hf ⟨_,defect_into h (coord t)⟩
  let z := coord t - (x : I → ℝ)
  have hz : z t = 1 := by simp [z,at_coord,show (x : I → ℝ) t = 0 from x.property]
  have hz' : defect h z = 0 := by
    unfold z
    rw [map_sub,sub_eq_zero]
    exact (congrArg Subtype.val hx).symm
  refine ⟨z,⟨hz,hz'⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  apply sub_eq_zero.mp
  apply defect_kernel h hn hd
  · rw [mem_directions,Pi.sub_apply,hy,hz,sub_self]
  rw [map_sub,hy',hz',sub_self]

def centre (h : IsCompl W (far n t)) (hn : 0 < n) (hd : n < Fintype.card I) : I → ℝ :=
  (one_centre h hn hd).exists.choose

theorem centre_spec (h : IsCompl W (far n t)) (hn : 0 < n) (hd : n < Fintype.card I) :
    centre h hn hd t = 1 ∧ defect h (centre h hn hd) = 0 :=
  (one_centre h hn hd).exists.choose_spec

end Centre

end LocalTest.Masked.Infinity
end
