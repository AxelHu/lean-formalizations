module
public import CommutingLifts.LieVerticesDadePair

/-!
# Local degrees of the two-term augmentation system
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

def corner (T : Subgroup G) :
    fixedPoints T X ⊕ Unit ≃ fixedPoints T (X ⊕ Unit) where
  toFun
    | Sum.inl i => ⟨Sum.inl i.val,fun g => congrArg Sum.inl (i.property g)⟩
    | Sum.inr u => ⟨Sum.inr u,fun _ => rfl⟩
  invFun
    | ⟨Sum.inl i,h⟩ => Sum.inl ⟨i,fun g => Sum.inl.inj (h g)⟩
    | ⟨Sum.inr u,_⟩ => Sum.inr u
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

theorem both (T : Subgroup G) (n : ℤ)
    (m : Morse.Matching weight (aug (fixedPoints T X) K) n) :
    (direct G K X).At T n ∧ (reverse G K X).At T (-n) := by
  constructor
  · exact Box.relabel (corner T) (by rintro (_|_) (_|_) <;> rfl)
      (by rintro (_|_) <;> rfl) (m.concentrated aug_step aug_square)
  · exact Box.relabel (corner T) (by rintro (_|_) (_|_) <;> rfl)
      (by rintro (_|_) <;> rfl) (m.reverse.concentrated
        (Morse.Matching.transpose_step aug_step) (Morse.Matching.transpose_sq aug_square))

variable (T Q : Subgroup G) (e : ∀ x y : G, x*y = y*x)

include e in
theorem fixed_iff : Nonempty (fixedPoints T (G ⧸ Q)) ↔ T ≤ Q := by
  constructor
  · rintro ⟨⟨u,hu⟩⟩ g hg
    obtain ⟨g₀,rfl⟩ := QuotientGroup.mk_surjective u
    have he : g₀⁻¹ * (g * g₀) ∈ Q := QuotientGroup.eq.mp (hu ⟨g,hg⟩).symm
    rwa [e g g₀,inv_mul_cancel_left] at he
  · intro h
    refine ⟨⟨↑(1 : G),fun g => ?_⟩⟩
    apply Eq.symm
    change (QuotientGroup.mk (1 : G) : G ⧸ Q) = QuotientGroup.mk (g.val * (1 : G))
    rw [QuotientGroup.eq,inv_one,one_mul,mul_one]
    exact h g.property

variable (K : Type) [Field K] [Fintype G]

include e in
theorem degrees :
    (direct G K (G ⧸ Q)).At T (if T ≤ Q then 1 else 0) ∧
    (reverse G K (G ⧸ Q)).At T (-(if T ≤ Q then 1 else 0)) := by
  by_cases h : T ≤ Q
  · rw [ite_eq_left h]
    exact both T 1 (pivot ((fixed_iff T Q e).mpr h).some K)
  · rw [ite_eq_right h]
    let : IsEmpty (fixedPoints T (G ⧸ Q)) :=
      not_nonempty_iff.mp (mt (fixed_iff T Q e).mp h)
    exact both T 0 (empty _ K)

end Dade

end LieVertices

end
end CommutingLifts
