module
public import CommutingLifts.LieVerticesLadderLie

/-!
# Source series and both elementary-divisor laws on actual affine lattices.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
open Flags.Flat.Shift
namespace Source.Elementary
variable {G : Type} [Group G] [Fintype G] {p : ℕ} [hp : Fact p.Prime] (h : Elementary G p)
    (K : Type) [Field K] [CharP K p] (R : Type) [CommRing R]

theorem series :
    Series.gen (Series.dim (h.translation K)) = Series.P p (height p G) := by
  have he := ((h.listed K).tower (s p) (generates p)).some.modular
    (by rw [PrimeLine.card,CharP.cast_eq_zero K p])
  rwa [PrimeLine.card] at he

theorem flag_series :
    Series.gen (Series.dim (h.rep K)) = Series.P p (height p G) := by
  rw [← h.series K]
  have he : Equivariant (h.translation K) (h.rep K) (h.comparison K).toLinearMap :=
    fun g x => (h.comparison_move K g x).symm
  exact congrArg Series.gen (funext fun i => (groupIso _ he i).symm.finrank_eq)

theorem ladder {a : ℕ} (ha : height p G = a+1) :
    letI := h.abelian
    Nonempty (Ladder R (B p) (h.translation R) a) := by
  let := h.abelian
  let := h.vector
  exact Recurring.ladder R h.action h.regular ((h.action.shift_rank h.regular).trans ha)

variable [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] {a : ℕ}

theorem ordinary (ha : height p G = a+1) :
    Nonempty (Series.Plain (h.translation R) p (a+1) (p : R)) := by
  let := h.abelian
  obtain ⟨d⟩ := h.ladder R ha
  have he := d.plain (s p) (generates p)
    (by rw [PrimeLine.card]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [PrimeLine.card] at he
  exact ⟨he⟩

theorem twisted (ha : height p G = a+1) (χ : G →* Rˣ) (hn : χ ≠ 1) :
    ∃ ζ : B p →* Rˣ, ζ (s p) ≠ 1 ∧
      Nonempty (Series.Twist (twistBy (h.translation R) χ) p a (Character.q ζ (s p))) := by
  let := h.abelian
  obtain ⟨d⟩ := h.ladder R ha
  have he := d.nontrivial (s p) (generates p)
    (by rw [PrimeLine.card]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
    (by rw [PrimeLine.card]; exact hp.out) χ hn
  rwa [PrimeLine.card] at he

end Source.Elementary

end LieVertices

end
end CommutingLifts
