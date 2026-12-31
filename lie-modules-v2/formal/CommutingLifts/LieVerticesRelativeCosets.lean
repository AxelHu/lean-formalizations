module
public import CommutingLifts.LieVerticesRelativeSections

/-!
# Complementary directions give precisely the affine sections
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


omit [FiniteDimensional K V] in
theorem section_complement (h : U ≤ m.plane) (H : m.Complements U) (q : m.plane ⧸ H.val) :
    IsCompl U (m.sectionSpace H.val q) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    let w : m.plane := ⟨x,h hx⟩
    have hz : w = 0 := Submodule.disjoint_def.mp H.property.disjoint w
      (show w ∈ m.inside U from hx) ((m.section_plane H.val q w).mp hx')
    exact congrArg Subtype.val hz
  · apply codisjoint_iff.mpr
    rw [eq_top_iff]
    obtain ⟨w,hw⟩ := H.val.mkQ_surjective q
    have hw' := (m.section_points H.val q w).mpr hw
    intro x _
    let z := m.o + w.val
    let y := m.center x - m.t x • w
    have hy : y ∈ m.inside U ⊔ H.val := by rw [H.property.sup_eq_top]; trivial
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨a.val,ha,b.val + m.t x • z,
      Submodule.add_mem _ ((m.section_plane H.val q b).mpr hb) (Submodule.smul_mem _ _ hw'),?_⟩
    rw [← add_assoc,← Submodule.coe_add,he]
    change x - m.t x • m.o - m.t x • w.val + m.t x • (m.o + w.val) = x
    rw [smul_add]
    abel

omit [FiniteDimensional K V] in
theorem inside_complement (h : U ≤ m.plane) (hc : IsCompl U X) :
    IsCompl (m.inside U) (m.inside X) := by
  constructor
  · exact Submodule.disjoint_def.mpr fun x hu hx =>
      Subtype.ext (Submodule.disjoint_def.mp hc.disjoint x.val (show x.val ∈ U from hu) hx)
  · apply codisjoint_iff.mpr
    rw [eq_top_iff]
    intro x _
    have hy : x.val ∈ U ⊔ X := by rw [hc.sup_eq_top]; trivial
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hy
    have hb' : b ∈ m.plane := by
      rw [← m.plane.add_mem_iff_right (h ha),he]
      exact x.property
    exact Submodule.mem_sup.mpr ⟨⟨a,h ha⟩,ha,⟨b,hb'⟩,hb,Subtype.ext he⟩

omit [FiniteDimensional K V] in
theorem section_of_point (x : m.plane) (hx : m.o + x.val ∈ X) :
    m.sectionSpace (m.inside X) ((m.inside X).mkQ x) = X := by
  ext v
  rw [m.mem_section,← map_smul,← sub_eq_zero,← map_sub,code_zero]
  change v - m.t v • m.o - m.t v • x.val ∈ X ↔ _
  rw [← sub_add_eq_sub_sub,← smul_add,X.sub_mem_iff_left (X.smul_mem _ hx)]

omit [FiniteDimensional K V] in
theorem point_of_spanning (hx : X ⊔ m.plane = ⊤) : ∃ x : m.plane, m.o + x.val ∈ X := by
  have hz : m.o ∈ X ⊔ m.plane := by rw [hx]; trivial
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hz
  refine ⟨-⟨b,hb⟩,?_⟩
  change m.o + -b ∈ X
  rwa [← he,add_neg_cancel_right]

omit [FiniteDimensional K V] in
theorem section_injective (H : Submodule K m.plane) :
    Function.Injective (m.sectionSpace H) := by
  intro q q' he
  obtain ⟨w,hw⟩ := H.mkQ_surjective q
  exact hw.symm.trans ((m.section_points H q' w).mp (he ▸ (m.section_points H q w).mpr hw))

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
