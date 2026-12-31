module

public import CommutingLifts.LieVerticesSmallPositiveCuts

/-!
# A surviving critical flag

Iterate the elementary hyperplane construction along the matching.
The existence of one critical cell suffices. No basis choice for
the building or computation of its action is needed.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Flags Flags.Chart Subgroup
open scoped Flags.Complement

namespace Bounds

variable {D P : Type} [Lattice D] [OrderTop D] [Fintype D] [CommGroup P] [Finite P]
    {l : D} (c : Chart P l) {p : ℕ} [hp : Fact p.Prime] (grp : IsPGroup p P)

include grp in
theorem positive_chart {a : ℕ} (hexp : ∀ g : P, g^p = 1) (ha : (c.sub l).index = p^a) :
    ∃ r : Rule l ⊤, r.Single (Chart.rank p (c.sub l)) ∧ Nonempty r.cells := by
  induction a generalizing l with
  | zero =>
    have hx : c.sub l = ⊤ := index_eq_one.mp (by rwa [pow_zero] at ha)
    have hl : l = ⊤ := top_le_iff.mp (c.reflect le_top le_rfl (hx.symm ▸ le_top))
    subst l
    refine ⟨(Short.singleton ⊤).rule,?_,?_⟩
    · rw [Chart.rank,c.top,index_top,Nat.log_of_lt hp.out.one_lt,Nat.cast_zero]
      exact Short.zero _
    · apply Fintype.card_pos_iff.mp
      rw [Short.count _ le_rfl]
      exact Nat.one_pos
  | succ a ih =>
    have hne : l ≠ ⊤ := by
      rintro rfl
      rw [c.top,index_top] at ha
      exact (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero a)).ne ha
    obtain ⟨z,hl,hz⟩ := c.maximal hne
    have step (y : Flags.Complement l z ⊤) : ((c.above (base y)).sub y.val).index = p^a := by
      have h := relIndex_mul_index (c.mono (base y))
      rw [ha,c.prime hl hz grp y,pow_succ'] at h
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos h
    choose B hB using fun y => ih (c.above (base y)) (step y)
    let A := fun y => (c.atom hl hz grp y).rule
    let anti := c.anti hl hz grp
    refine ⟨Flags.Complement.glue hl le_top anti A B,?_,?_⟩
    · apply Flags.Complement.concentration hl le_top anti A B (fun _ => 1)
      · exact fun y => (c.atom hl hz grp y).one (c.different hl hz y)
      · intro y
        rw [← c.lower_rank grp hl hz y]
        exact (hB y).1
    · obtain ⟨y⟩ := positive_cut c hexp hl hz
      obtain ⟨b⟩ := (hB y).2
      obtain ⟨r⟩ := Fintype.card_pos_iff.mp
        (show 0 < Fintype.card (A y).cells by
          rw [show Fintype.card (A y).cells = 1 from (c.atom hl hz grp y).count (base y)]
          exact Nat.one_pos)
      exact ⟨Flags.Complement.factors hl le_top anti A B ⟨y,r,b⟩⟩

end Bounds

end
end CommutingLifts.LieVertices.Small
