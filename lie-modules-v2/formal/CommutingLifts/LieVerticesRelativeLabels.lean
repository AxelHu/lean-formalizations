module
public import CommutingLifts.LieVerticesRelativeCosets

/-!
# The bijection with hyperplanes and its translation rule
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


def labelSection (h : U ≤ m.plane) (hu : finrank K U = 1) (c : m.Labels U) :
    Sections (⊤ : Space K V) (toDual U) :=
  ⟨toDual (m.sectionSpace c.1.val c.2),
    (point_complement hu).mpr (m.section_complement h c.1 c.2)⟩

def sections (h : U ≤ m.plane) (hu : finrank K U = 1) :
    m.Labels U ≃ Sections (⊤ : Space K V) (toDual U) :=
  Equiv.ofBijective (m.labelSection h hu) (by
    constructor
    · rintro ⟨H,q⟩ ⟨J,r⟩ he
      have he' : m.sectionSpace H.val q = m.sectionSpace J.val r :=
        congrArg (fun l => ofDual l.val) he
      have he'' := congrArg m.inside he'
      rw [m.section_direction,m.section_direction] at he''
      have heq : H = J := Subtype.ext he''
      subst J
      rw [m.section_injective H.val he']
    · intro l
      let X := ofDual l.val
      have hc : IsCompl U X := (point_complement hu).mp l.property
      have ht : X ⊔ m.plane = ⊤ := top_unique
        (hc.symm.sup_eq_top.symm.le.trans (sup_le_sup_left h X))
      obtain ⟨w,hw⟩ := m.point_of_spanning ht
      refine ⟨⟨⟨m.inside X,m.inside_complement h hc⟩,(m.inside X).mkQ w⟩,?_⟩
      exact Subtype.ext (congrArg toDual (m.section_of_point w hw)))

def shiftLabel (U : Submodule K V) (v : m.plane) : Equiv.Perm (m.Labels U) where
  toFun c := ⟨c.1,c.2 + c.1.val.mkQ v⟩
  invFun c := ⟨c.1,c.2 - c.1.val.mkQ v⟩
  left_inv c := by simp
  right_inv c := by simp

omit [FiniteDimensional K V] in
theorem translate_section (v : m.plane) (H : Submodule K m.plane) (q : m.plane ⧸ H) :
    (m.sectionSpace H q).map (m.tau le_rfl v).toLinearMap =
      m.sectionSpace H (q + H.mkQ v) := by
  ext x
  rw [Submodule.mem_map_equiv,m.tau_back,m.mem_section,m.mem_section,
    map_sub,map_smul,m.center_plane,map_sub,map_smul,map_sub,map_smul,m.mem_plane.mp v.property,
    smul_zero,sub_zero,smul_add,sub_eq_iff_eq_add]

def translation (v : m.plane) := (m.action le_rfl le_rfl).move v

theorem stable (h : U ≤ m.plane) (v : m.plane) :
    (m.translation v).perm (toDual U) = toDual U :=
  congrArg toDual (m.fixes_plane le_rfl v h)

theorem label_action (h : U ≤ m.plane) (hu : finrank K U = 1) (v : m.plane) (c : m.Labels U) :
    m.sections h hu (m.shiftLabel U v c) =
      (m.translation v).onSections (m.stable h v) (m.sections h hu c) :=
  Subtype.ext (congrArg toDual (m.translate_section v c.1.val c.2).symm)

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
