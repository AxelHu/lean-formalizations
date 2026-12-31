import Infinity.Centre

/-! # Equivariant retraction and the fixed point equivalence without irreducibility -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity

section Through

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

/-- The complement of exterior vectors through the affine point x. -/
def through (n : ℕ) (t : I) (x : I → ℝ) : Submodule ℝ (Grade I n → ℝ) :=
  LinearMap.range (jet n x (coord t)).mulVecLin

theorem through_fix {x : I → ℝ} (hx : x t = 1)
    {v : Grade I n → ℝ} (hv : v ∈ through n t x) :
    jet n x (coord t) *ᵥ v = v := by
  obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hv
  rw [mulVecLin_apply,mulVec_mulVec,same_row,dot,hx,one_smul]

theorem remainder {x : I → ℝ} (hx : x t = 1) (v : Grade I n → ℝ) :
    v - jet n x (coord t) *ᵥ v ∈ far n t := by
  rw [mem_far,mulVec_sub,mulVec_mulVec,split_left,hx,one_smul,sub_self]

theorem complement (n : ℕ) {x : I → ℝ} (hx : x t = 1) :
    IsCompl (through n t x) (far n t) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro v hv h₀
    have h := congrArg (fun y => jet n x (coord t) *ᵥ y) ((mem_far t v).mp h₀)
    dsimp only at h
    rw [mulVec_mulVec,split_right,through_fix hx hv,mulVec_zero] at h
    exact h
  apply codisjoint_iff.mpr
  apply top_unique
  intro v _
  exact Submodule.mem_sup.mpr ⟨_,LinearMap.mem_range.mpr ⟨v,rfl⟩,_,remainder hx v,
    add_sub_cancel _ _⟩

theorem projector_through (n : ℕ) {x : I → ℝ} (hx : x t = 1) :
    projector (complement n hx) = jet n x (coord t) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have h := complement n hx
  have he := (Submodule.IsCompl.projection_apply_eq_zero_iff h).mpr
    (remainder hx (Pi.single i 1))
  rw [map_sub,sub_eq_zero] at he
  rw [project,he]
  exact Submodule.IsCompl.projection_apply_left h ⟨_,LinearMap.mem_range.mpr ⟨_,rfl⟩⟩

end Through

section Morphisms

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

theorem centre_through (hn : 0 < n) (hd : n < Fintype.card I) {x : I → ℝ}
    (hx : x t = 1) : centre (complement n hx) hn hd = x := by
  have hh := complement n hx
  apply (one_centre hh hn hd).unique (centre_spec hh hn hd)
  refine ⟨hx,?_⟩
  funext i
  change trace (projector hh * jet n x (coord i)) - trace (projector hh) * x i = 0
  rw [projector_through n hx,trace_mul_comm,same_column,dot,trace_smul,smul_eq_mul,mul_comm,sub_self]

theorem through_map {P : Basis I} (hm : coord t ᵥ* P.val = coord t) (x : I → ℝ)
    {v : Grade I n → ℝ} (hv : v ∈ through n t x) :
    compound n P.val *ᵥ v ∈ through n t (P.val *ᵥ x) := by
  obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hv
  apply LinearMap.mem_range.mpr
  refine ⟨compound n P.val *ᵥ z,?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,intertwine,hm,mulVec_mulVec]

theorem centre_map {P : Basis I} {W' : Submodule ℝ (Grade I n → ℝ)}
    (h : IsCompl W (far n t)) (h' : IsCompl W' (far n t))
    (hm : coord t ᵥ* P.val = coord t) (hw : ∀ v ∈ W, compound n P.val *ᵥ v ∈ W')
    (hn : 0 < n) (hd : n < Fintype.card I) :
    P.val *ᵥ centre h hn hd = centre h' hn hd := by
  apply (one_centre h' hn hd).unique _ (centre_spec h' hn hd)
  exact ⟨(read_row t _ hm _).trans (centre_spec h hn hd).1,by
    rw [defect_natural h h' hm hw,(centre_spec h hn hd).2,mulVec_zero]⟩

end Morphisms

section Equivalence

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
variable {t : I} {W : Submodule ℝ (Grade I n → ℝ)}

open MeasureTheory
variable {A : Type*} [MeasurableSpace A] {p : Measure A} {P : A → Basis I}

/-- No irreducibility is required. Any proper positive degree detects
the existence of a common affine fixed point. -/
theorem fixed_iff (hn : 0 < n) (hd : n < Fintype.card I)
    (hr : ∀ᵐ a ∂p, coord t ᵥ* (P a).val = coord t) :
    (∃ x : I → ℝ, x t = 1 ∧ ∀ᵐ a ∂p, (P a).val *ᵥ x = x) ↔
      ∃ W, IsCompl W (far n t) ∧ invariant p P W := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨through n t x,complement n hx,?_⟩
    filter_upwards [hr,he] with a ha hb
    intro v hv
    have h := through_map ha x hv
    rw [hb] at h
    exact h
  rintro ⟨W,h,hw⟩
  refine ⟨centre h hn hd,(centre_spec h hn hd).1,?_⟩
  filter_upwards [hr,hw] with a ha hb
  exact centre_map h h ha hb hn hd

end Equivalence

end LocalTest.Masked.Infinity
end
