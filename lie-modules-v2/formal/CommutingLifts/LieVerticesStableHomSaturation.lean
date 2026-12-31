module
public import CommutingLifts.LieVerticesStableHomTrace

/-!
# The saturation of the dual image consists of the maps landing in the group-ring ideal.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MonoidAlgebra Smith Norms
namespace StableHom

variable {R G M V : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (ρ : Representation R G M)
variable (w : A R G)

def Saturates : Prop :=
  ∀ (r : R), r ≠ 0 → ∀ x : A R G, r • x ∈ ideal w → x ∈ ideal w

def land (a : maps ρ (regular R G)) (h : ∀ x, a.val x ∈ ideal w) :
    maps ρ (action w) :=
  ⟨a.val.codRestrict (ideal w) h,belongs ρ _ fun g x => Subtype.ext (move ρ a g x)⟩

theorem access_land (a : maps ρ (regular R G)) (h : ∀ x, a.val x ∈ ideal w) :
    access ρ w (land ρ w a h) = read ρ a := rfl

variable [Fintype G]

theorem into_maps (hw : Saturates w) {f u : Dual R M} {r : R} (hr : r ≠ 0)
    (e : (ρ.asAlgebraHom w).dualMap u = r • f) :
    f ∈ (access ρ w).range := by
  have ha : includeMaps ρ w (multiply ρ w (full ρ u)) = r • full ρ f := by
    apply read_injective ρ
    rw [map_smul,read_full]
    change access ρ w (multiply ρ w (full ρ u)) = _
    rw [access_multiply,read_full,e]
  have hh : ∀ x, (full ρ f).val x ∈ ideal w := by
    intro x
    apply hw r hr
    change (r • full ρ f).val x ∈ ideal w
    rw [← ha]
    exact ((multiply ρ w (full ρ u)).val x).property
  exact ⟨land ρ w _ hh,(access_land ρ w _ hh).trans (read_full ρ _)⟩

theorem order_in_range [Projective R M] (a : maps ρ (action w)) :
    (Fintype.card G : R) • access ρ w a ∈ (ρ.asAlgebraHom w).dualMap.range := by
  rw [← map_smul,← trace_iff]
  refine ⟨a.val,?_⟩
  refine Eq.trans (norm_apply (ρ.linHom (action w)) a.val) ?_
  change ∑ g : G, (ρ.linHom (action w)) g a.val = (Fintype.card G : R) • a.val
  have ha : ∀ g : G, (ρ.linHom (action w)) g a.val = a.val := a.property
  simp only [ha, sum_const,card_univ,Nat.cast_smul_eq_nsmul]

end StableHom

end LieVertices

end
end CommutingLifts
