module
public import CommutingLifts.LieVerticesRelativeOrigin

/-!
# Transverse vectors classified by their unique transverse line
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule Geometry

namespace Vector

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E H : Submodule K V}


theorem not_in (l : Sections E H) {x : V} (hx : x ∈ l.val) (hn : x ≠ 0) : x ∉ H :=
  fun he => hn (Submodule.disjoint_def.mp (disjoint_iff.mpr
    (atom_inf l.property.2 l.property.1.2)) x hx he)

theorem span_eq (l : Sections E H) {x : V} (hx : x ∈ l.val) (hn : x ≠ 0) :
    K ∙ x = l.val :=
  dim_eq ((span_singleton_le_iff_mem _ _).mpr hx) (by
    rw [l.property.2]
    exact (finrank_span_singleton hn).ge)

def outside (E H : Submodule K V) :
    (Σ l : Sections E H, {x : l.val // x ≠ 0}) ≃ {x : E // x.val ∉ H} :=
  Equiv.ofBijective
    (fun c => ⟨⟨c.2.val.val,c.1.property.1.1 c.2.val.property⟩,
      not_in c.1 c.2.val.property (fun he => c.2.property (Subtype.ext he))⟩) (by
      constructor
      · rintro ⟨l,x⟩ ⟨k,y⟩ he
        have he' : x.val.val = y.val.val := congrArg (fun c => c.val.val) he
        have h₁ := span_eq l x.val.property (fun hz => x.property (Subtype.ext hz))
        have h₂ := span_eq k y.val.property (fun hz => y.property (Subtype.ext hz))
        rw [he'] at h₁
        have hl : l = k := Subtype.ext (h₁.symm.trans h₂)
        subst k
        have hx : x = y := Subtype.ext (Subtype.ext he')
        rw [hx]
      · rintro ⟨⟨x,hx⟩,hn⟩
        have hz : x ≠ 0 := fun he => hn (show x ∈ H from he.symm ▸ H.zero_mem)
        have ha : x ∈ K ∙ x := Submodule.mem_span_singleton_self _
        let l : Sections E H := ⟨K ∙ x,⟨⟨(span_singleton_le_iff_mem _ _).mpr hx,
          fun he => hn (he ha)⟩,finrank_span_singleton hz⟩⟩
        exact ⟨⟨l,⟨⟨x,ha⟩,fun he => hz (congrArg Subtype.val he)⟩⟩,rfl⟩)

omit [FiniteDimensional K V] in
def within (h : H ≤ E) : {x : E // x.val ∈ H} ≃ H where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Vector

end
end CommutingLifts.LieVertices.Relative
