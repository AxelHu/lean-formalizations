module
public import CommutingLifts.LieVerticesOrbitLift
public import CommutingLifts.LieVerticesMatrix

/-!
# Lifting one-sided inverses in an arbitrary algebra with operator action.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Cancellation
namespace Detection

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    {P : Subgroup G} (f e : A) (hf : ∀ g : P, g • f = f) (he : ∀ g : P, g • e = e)
    (ee : IsIdempotentElem e)

include hf he ee in
theorem right (ef : e * f = f)
    (loc : ∀ Q ≤ P, ∃ s : invariantRing Q A, Small Q (e - f * s.val)) :
    ∃ s : invariantRing P A, f * s.val = e := by
  let d := AddMonoidHom.mulLeft f
  let c := AddMonoidHom.mulLeft e
  have hd : Commutes P d := fun g x => by
    change f * (g • x) = g • (f * x)
    rw [smul_mul',hf]
  have hc : Commutes P c := fun g x => by
    change e * (g • x) = g • (e * x)
    rw [smul_mul',he]
  have hv : OnFixed P d c := by
    apply fixed_lift hd hc
    · intro x
      change e * (e * x) = e * x
      rw [← mul_assoc,ee.eq]
    · intro x
      change e * (f * x) = f * x
      rw [← mul_assoc,ef]
    · intro Q h x
      obtain ⟨s,hs⟩ := loc Q h
      refine ⟨s*x,?_⟩
      have h₀ := hs.right x
      rw [sub_mul,mul_assoc] at h₀
      exact h₀
  obtain ⟨s,hs⟩ := hv 1
  exact ⟨s,hs.trans (mul_one e)⟩

include hf he ee in
theorem left (fe : f * e = f)
    (loc : ∀ Q ≤ P, ∃ s : invariantRing Q A, Small Q (e - s.val * f)) :
    ∃ s : invariantRing P A, s.val * f = e := by
  let d := AddMonoidHom.mulRight f
  let c := AddMonoidHom.mulRight e
  have hd : Commutes P d := fun g x => by
    change g • x * f = g • (x * f)
    rw [smul_mul',hf]
  have hc : Commutes P c := fun g x => by
    change g • x * e = g • (x * e)
    rw [smul_mul',he]
  have hv : OnFixed P d c := by
    apply fixed_lift hd hc
    · intro x
      change x * e * e = x * e
      rw [mul_assoc,ee.eq]
    · intro x
      change x * f * e = x * f
      rw [mul_assoc,fe]
    · intro Q h x
      obtain ⟨s,hs⟩ := loc Q h
      refine ⟨x*s,?_⟩
      have h₀ := hs.left x
      rw [mul_sub,← mul_assoc] at h₀
      exact h₀
  obtain ⟨s,hs⟩ := hv 1
  exact ⟨s,hs.trans (one_mul e)⟩

end Detection

end LieVertices

end
end CommutingLifts
