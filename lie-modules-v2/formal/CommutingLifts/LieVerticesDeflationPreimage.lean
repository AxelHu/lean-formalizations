module
public import CommutingLifts.LieVerticesDeflationSylow

/-!
# Pull a subgroup of the quotient back to an actual subgroup of the original permutation group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith IndFixed
namespace Deflation

variable {G T J : Type} [Group G] [Group T] [Group J] {H : Subgroup G}
    (φ : H →* T) (hφ : Function.Surjective φ) (i : J →* T) (hi : Function.Injective i)

abbrev pre := (i.range.comap φ).map H.subtype

def into : pre φ i →* H := Subgroup.inclusion (Subgroup.map_subtype_le _)

theorem within (g : pre φ i) : φ (into φ i g) ∈ i.range := by
  obtain ⟨u,hu,he⟩ := g.property
  have hg : u = into φ i g := Subtype.ext he
  exact Subgroup.mem_comap.mp (hg ▸ hu)

def iso (hi : Function.Injective i) : J ≃* i.range :=
  MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),by
      rintro ⟨x,y,rfl⟩
      exact ⟨y,rfl⟩⟩

def onto (hi : Function.Injective i) : pre φ i →* J :=
  (iso i hi).symm.toMonoidHom.comp ((φ.comp (into φ i)).codRestrict i.range (within φ i))

theorem square (g : pre φ i) : i (onto φ i hi g) = φ (into φ i g) := by
  let w : i.range := ⟨φ (into φ i g),within φ i g⟩
  exact congrArg (fun t : i.range => t.val) ((iso i hi).apply_symm_apply w)

theorem select (g : H) (t : J) (h : φ g = i t) :
    ∃ u : pre φ i, into φ i u = g ∧ onto φ i hi u = t := by
  let u : pre φ i := ⟨g.val,g,Subgroup.mem_comap.mpr ⟨t,h.symm⟩,rfl⟩
  exact ⟨u,rfl,hi ((square φ i hi u).trans h)⟩

include hφ in
theorem surj : Function.Surjective (onto φ i hi) := by
  intro t
  obtain ⟨g,hg⟩ := hφ (i t)
  obtain ⟨u,_,hu⟩ := select φ i hi g t hg
  exact ⟨u,hu⟩

end Deflation

end LieVertices

end
end CommutingLifts
