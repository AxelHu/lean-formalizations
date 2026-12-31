module
public import CommutingLifts.LieVerticesOrbitRankBalance
public import CommutingLifts.LieVerticesBoxSummands

/-!
# Homology of a direct sum with both group actions.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Dade
namespace Box.System

variable {G K X Y : Type} [Group G] [Field K] [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (a : System G K X) (b : System G K Y)

theorem direct :
    ∃ e : (a.H × b.H) ≃ₗ[K] (a.sum b).H, ∀ (g : G) x,
      (a.sum b).rep g (e x) = e ((a.rep.prod b.rep) g x) := by
  obtain ⟨s⟩ := Retraction.exists_retraction (lin_sq a.square)
  obtain ⟨t⟩ := Retraction.exists_retraction (lin_sq b.square)
  obtain ⟨r⟩ := Retraction.exists_retraction (lin_sq (a.sum b).square)
  let j := (a.injectLeft b).descend s r
  let k := (a.injectRight b).descend t r
  let p := (a.projectLeft b).descend r s
  let q := (a.projectRight b).descend r t
  have l (x : a.H) : p (j x) = x ∧ q (j x) = 0 := by
    unfold j p q
    change (a.projectLeft b).descend r s (r.π ((a.injectLeft b).f (s.ι x))) = x ∧
      (a.projectRight b).descend r t (r.π ((a.injectLeft b).f (s.ι x))) = 0
    have hc := (a.injectLeft b).cycle (s.closed x)
    rw [(a.projectLeft b).at_cycle r s hc, (a.projectRight b).at_cycle r t hc]
    exact ⟨s.retract x, map_zero t.π⟩
  have m (y : b.H) : p (k y) = 0 ∧ q (k y) = y := by
    unfold k p q
    change (a.projectLeft b).descend r s (r.π ((a.injectRight b).f (t.ι y))) = 0 ∧
      (a.projectRight b).descend r t (r.π ((a.injectRight b).f (t.ι y))) = y
    have hc := (a.injectRight b).cycle (t.closed y)
    rw [(a.projectLeft b).at_cycle r s hc, (a.projectRight b).at_cycle r t hc]
    exact ⟨map_zero s.π, t.retract y⟩
  have re (v : (a.sum b).H) : j (p v) + k (q v) = v := by
    unfold p q j k
    change (a.injectLeft b).descend s r (s.π ((a.projectLeft b).f (r.ι v))) +
      (a.injectRight b).descend t r (t.π ((a.projectRight b).f (r.ι v))) = v
    rw [(a.injectLeft b).at_cycle s r ((a.projectLeft b).cycle (r.closed v)),
      (a.injectRight b).at_cycle t r ((a.projectRight b).cycle (r.closed v)), ← map_add]
    have eq : (a.injectLeft b).f ((a.projectLeft b).f (r.ι v)) +
        (a.injectRight b).f ((a.projectRight b).f (r.ι v)) = r.ι v := by
      funext i
      cases i with
      | inl i => exact add_zero _
      | inr i => exact zero_add _
    rw [eq, r.retract]
  have bij : Function.Bijective (j.coprod k) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨p.prod q,?_,re⟩
    rintro ⟨x,y⟩
    change (p (j x + k y), q (j x + k y)) = _
    rw [map_add,map_add,(l x).1,(l x).2,(m y).1,(m y).2,add_zero,zero_add]
  refine ⟨LinearEquiv.ofBijective _ bij,?_⟩
  rintro g ⟨x,y⟩
  change (a.sum b).rep g (j x + k y) = j (a.rep g x) + k (b.rep g y)
  rw [map_add]
  exact congrArg₂ (· + ·) ((a.injectLeft b).acts s r g x).symm
    ((a.injectRight b).acts t r g y).symm

end Box.System

end LieVertices

end
end CommutingLifts
