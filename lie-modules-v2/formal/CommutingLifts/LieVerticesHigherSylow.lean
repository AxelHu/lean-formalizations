module

public import CommutingLifts.LieVerticesHigherIndexBound

/-!
# The square-free exponent criterion using only integral Sylow restrictions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

open PrimeLine

variable [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]

namespace ByRestriction

theorem killed {ρ : Rep R G A} {p : ℕ} [hp : Fact p.Prime]
    (d : ByRestriction (B p) ρ) (n : ℕ) (x : GroupH ρ (n+1)) : p • x = 0 := by
  have hr : (Fintype.card (B p) : R) ≠ 0 := by rw [PrimeLine.card]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpr : (Fintype.card (B p)).Prime := by rw [PrimeLine.card]; exact hp.out
  have h := d.factors (s p) (generates p) hr hpr 1 1 (fun _ => one_pow _) n
  rw [twist_trivial] at h
  have he := h.killed (Character.extra_dvd _ _ (generates p)) x
  rwa [Nat.cast_smul_eq_nsmul,PrimeLine.card] at he

end ByRestriction

variable [Fintype G] (ρ : Rep R G A)

/-- For each prime only one actual Sylow decomposition is needed.
There is no localization or positive-degree input in this criterion. -/
def SylowDecompositions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∣ Fintype.card G →
    ∃ T : Sylow p G, ByRestriction (B p) (Norms.sub ρ T.toSubgroup)

variable (d : SylowDecompositions ρ)

include d in
theorem squarefree_sylow (n : ℕ) :
    Squarefree (AddMonoid.exponent (GroupH ρ (n+1))) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp h
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ Fintype.card G :=
    (dvd_mul_right p p).trans (h.trans (order_dvd ρ n))
  obtain ⟨T,k⟩ := d p hd
  exact T.not_dvd_index (Nat.dvd_of_mul_dvd_mul_left hp.pos
    (h.trans (index_bound ρ T.toSubgroup (n+1) p (k.killed n))))

end
end CommutingLifts.LieVertices.Higher
