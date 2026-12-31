module
public import CommutingLifts.LieVerticesIntegralRelabel

/-!
# The canonical pivot commutes with every stabilizer element
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral.Split

variable {D : Type} [Lattice D] {l z r : D}
variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)

variable (g : D ≃o D) (gl : g l = l) (gz : g z = z) (gr : g r = r)

open Send

variable [Fintype D]

theorem missing {x : Chain l r} (h : EmptyPart l z r x) :
    (matching hl hr anti).point x =
      some (Gap.pivot z (Gap.leftEnd hl hr x h) (Gap.rightEnd hl hr x h)) := by
  unfold matching Complement.glue
  erw [Layer.point_miss (hit := hits) (Complement.unique anti) Complement.up
    (Gap.voidLayer hl hr) (fun y => Cut.product (idle l y.val) (idle y.val r)) h]
  rfl

include gz in
theorem point (x : Chain l r) :
    (matching hl hr anti).point (relabel g gl gr x) =
      Option.map g ((matching hl hr anti).point x) := by
  by_cases h : ∃ y : Complement l z r, hits y x
  · rw [(hit_iff hl hr anti _).mpr h,
      (hit_iff hl hr anti _).mpr ((has g gl gz gr x).mpr h)]
    rfl
  have k := mt (has g gl gz gr x).mp h
  obtain ⟨hb,ha⟩ := (gap g gl gz gr (Gap.valid hl hr h)).unique (Gap.valid hl hr k)
  rw [missing hl hr anti h,missing hl hr anti k,← hb,← ha,Option.map_some]
  simp only [Gap.pivot,map_sup,map_inf,gz]

include gz in
theorem low (x : Chain l r) (hx : (matching hl hr anti).Upper x) :
    (matching hl hr anti).Upper (relabel g gl gr x) := by
  obtain ⟨i,hi,hn⟩ := hx
  exact ⟨g i,by rw [point hl hr anti g gl gz gr,hi]; rfl,mt (mem g gl gr x i).mp hn⟩

omit [Fintype D] in
theorem invariant (x y : Chain l r) :
    coefficient (relabel g gl gr x) (relabel g gl gr y) = coefficient x y := by
  apply Int.cast_injective (α := ℚ)
  rw [rat,rat]
  exact Send.differential g.toOrderEmbedding gl gr ℚ y x

variable (R : Type) [CommRing R]

theorem boundary_move (u : Chain l r → R) :
    d R l r (u ∘ relabel g gl gr) = d R l r u ∘ relabel g gl gr := by
  funext i
  rw [d_apply,Function.comp_apply,d_apply]
  conv_rhs => rw [← Equiv.sum_comp (relabel g gl gr)]
  simp only [invariant,Function.comp_apply]

end Flags.Integral.Split

end LieVertices

end
end CommutingLifts
