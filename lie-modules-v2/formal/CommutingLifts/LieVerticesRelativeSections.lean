module
public import CommutingLifts.LieVerticesRelativeInvariants

/-!
# Linear complements and the affine coset indexing a section
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]

theorem point_complement (hu : finrank K U = 1) :
    Point (⊤ : Space K V) (toDual U) (toDual X) ↔ IsCompl U X := by
  constructor
  · intro hp
    have hs : X ⊔ U = ⊤ := hp.rise.2
    have hz : X ⊓ U = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      have he := defect (U := U) (x := toDual X) hp.rise.2
      rw [dim_top] at he
      change dim (toDual U) + dim (toDual X) + finrank K (X ⊓ U : Submodule K V) = _ at he
      have hd := dim_add U
      have h₁ := hp.2
      omega
    exact (isCompl_iff.mpr ⟨disjoint_iff.mpr hz,codisjoint_iff.mpr hs⟩).symm
  · intro hc
    have he : dim (toDual X) = 1 := by
      have := finrank_add_eq_of_isCompl hc
      have := dim_add X
      omega
    refine ⟨⟨le_top,?_⟩,he⟩
    intro hl
    have ht : X = ⊤ := (sup_eq_right.mpr (show U ≤ X from hl)).symm.trans hc.sup_eq_top
    rw [ht] at he
    exact zero_ne_one (Geometry.zero.symm.trans he)

omit [FiniteDimensional K V] in
theorem code_zero (H : Submodule K V) (x : V) : H.mkQ x = 0 ↔ x ∈ H := by
  rw [← LinearMap.mem_ker,H.ker_mkQ]

abbrev inside (U : Submodule K V) := U.comap m.plane.subtype

abbrev Complements (U : Submodule K V) :=
  {H : Submodule K m.plane // IsCompl (m.inside U) H}

abbrev Labels (U : Submodule K V) := Σ H : m.Complements U, m.plane ⧸ H.val

def center : V →ₗ[K] m.plane :=
  (LinearMap.id - m.t.smulRight m.o).codRestrict m.plane (by
    intro x
    rw [mem_plane]
    change m.t (x - m.t x • m.o) = 0
    rw [map_sub,map_smul,m.unit,smul_eq_mul,mul_one,sub_self])

omit [FiniteDimensional K V] in
theorem center_at (x : V) : (m.center x).val = x - m.t x • m.o := rfl

omit [FiniteDimensional K V] in
theorem center_plane (v : m.plane) : m.center v.val = v := by
  exact Subtype.ext (by rw [m.center_at,m.mem_plane.mp v.property,zero_smul,sub_zero])

omit [FiniteDimensional K V] in
theorem center_origin : m.center m.o = 0 := by
  exact Subtype.ext (by rw [m.center_at,m.unit,one_smul,sub_self]; rfl)

def sectionSpace (H : Submodule K m.plane) (q : m.plane ⧸ H) : Submodule K V :=
  LinearMap.ker (H.mkQ.comp m.center - m.t.smulRight q)

omit [FiniteDimensional K V] in
theorem mem_section (H : Submodule K m.plane) (q : m.plane ⧸ H) (x : V) :
    x ∈ m.sectionSpace H q ↔ H.mkQ (m.center x) = m.t x • q := by
  rw [sectionSpace,LinearMap.mem_ker]
  change H.mkQ (m.center x) - m.t x • q = 0 ↔ _
  exact sub_eq_zero

omit [FiniteDimensional K V] in
theorem section_plane (H : Submodule K m.plane) (q : m.plane ⧸ H) (x : m.plane) :
    x.val ∈ m.sectionSpace H q ↔ x ∈ H := by
  rw [m.mem_section,m.center_plane,m.mem_plane.mp x.property,zero_smul,code_zero]

omit [FiniteDimensional K V] in
theorem section_points (H : Submodule K m.plane) (q : m.plane ⧸ H) (x : m.plane) :
    m.o + x.val ∈ m.sectionSpace H q ↔ H.mkQ x = q := by
  rw [m.mem_section,map_add,m.center_origin,m.center_plane,zero_add,map_add,m.unit,
    m.mem_plane.mp x.property,add_zero,one_smul]

omit [FiniteDimensional K V] in
theorem section_direction (H : Submodule K m.plane) (q : m.plane ⧸ H) :
    m.inside (m.sectionSpace H q) = H := by
  ext x
  exact m.section_plane H q x

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
