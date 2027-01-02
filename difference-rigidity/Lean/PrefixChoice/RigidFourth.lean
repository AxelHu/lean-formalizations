module
public import PrefixChoice.RigidSplit

/-!
# Completing the missing corner by a two-step polynomial identity
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

variable {A B : Type} {T : Channel ι 𝕜}

namespace Split

variable (P : Split T A B) {x y z : ι}

variable [Infinite 𝕜]

theorem turn (lxy : P.l x = P.l y) (ryz : P.r y = P.r z)
    (hl : P.l x ≠ P.l z) (hr : P.r x ≠ P.r z) :
    ∑ u, T.rate x u * T.rate u z = 2 * (T.rate x y * T.rate y z) := by
  rw [T.two_steps,P.skew hl hr,zero_add,P.second hl hr]
  rw [P.first x y,P.first y z,ryz,← lxy,P.vanish_l _ _ hl,P.vanish_r _ _ hr,
    zero_mul,mul_zero,zero_add,add_zero]
  have h := P.normal y
  rw [ryz,← lxy] at h
  congr 1
  conv_lhs =>
    rw [← mul_one (_ * _)]
    rhs
    rw [← h]
  ring

theorem alternate (lxy : P.l x = P.l y) (ryz : P.r y = P.r z)
    (hl : P.l x ≠ P.l z) (hr : P.r x ≠ P.r z)
    (hx : T.Edge x y) (hz : T.Edge y z) :
    ∃ u, u ≠ y ∧ T.Edge x u ∧ T.Edge u z := by
  by_contra h
  have he : ∀ u ∈ univ, u ≠ y → T.rate x u * T.rate u z = 0 := by
    intro u _ hne
    by_contra h0
    exact h ⟨u,hne,mul_ne_zero_iff.mp h0⟩
  have ht := P.turn lxy ryz hl hr
  rw [sum_eq_single_of_mem y (mem_univ _) he,two_mul] at ht
  exact (mul_ne_zero hx hz) (left_eq_add.mp ht)

/-- A right step followed by a left step admits the opposite
ordering with both endpoints unchanged. Signs of the rates do
not have to agree. -/
theorem fourth (hl : P.l x ≠ P.l z) (hr : P.r x ≠ P.r z)
    (lxy : P.l x = P.l y) (ryz : P.r y = P.r z)
    (hx : T.Edge x y) (hz : T.Edge y z) :
    ∃ u, P.r x = P.r u ∧ P.l u = P.l z ∧ T.Edge x u ∧ T.Edge u z := by
  obtain ⟨u,hne,h₁,h₂⟩ := P.alternate lxy ryz hl hr hx hz
  rcases P.one_axis h₁ with h | h
  · rcases P.one_axis h₂ with hu | hu
    · exact (hl (h.trans hu)).elim
    exact (hne (P.identify (h.symm.trans lxy) (hu.trans ryz.symm))).elim
  rcases P.one_axis h₂ with hu | hu
  · exact ⟨u,h,hu,h₁,h₂⟩
  exact (hr (h.trans hu)).elim

end Split

end PrefixChoice.Rigid
