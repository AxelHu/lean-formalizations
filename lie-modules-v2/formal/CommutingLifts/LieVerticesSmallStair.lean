module

public import CommutingLifts.LieVerticesSmallCutBound

/-!
# An upper bound for the number of critical flags

Each cut steps down by one in p-rank. The product of the upper
bounds is p^(a choose 2). Equality is not needed.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Flags Flags.Chart Subgroup
open scoped Flags.Complement

namespace Bounds

def stair (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => p^a * stair p a

variable {D P : Type} [Lattice D] [OrderTop D] [Fintype D] [Group P] [Finite P]
    {l z : D} (c : Chart P l) {p : ℕ} [hp : Fact p.Prime] (grp : IsPGroup p P)

omit [OrderTop D] in
theorem glue_bound {l z r : D} (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Flags.Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Flags.Complement l z r, Rule l y.val)
    (B : ∀ y : Flags.Complement l z r, Rule y.val r) {a b : ℕ}
    (ha : ∀ y, Fintype.card (A y).cells = a)
    (hb : ∀ y, Fintype.card (B y).cells ≤ b) :
    Fintype.card (Flags.Complement.glue hl hr anti A B).cells ≤
      Fintype.card (Flags.Complement l z r) * (a * b) := by
  rw [← Fintype.card_congr (Flags.Complement.factors hl hr anti A B),Fintype.card_sigma]
  refine le_trans (b := ∑ _ : Flags.Complement l z r, a * b) (sum_le_sum ?_) ?_
  · intro y _
    rw [Fintype.card_prod,ha]
    exact Nat.mul_le_mul_left _ (hb y)
  · simp

include grp in
theorem chart_bound {a : ℕ} (ha : (c.sub l).index = p^a) :
    ∃ r : Rule l ⊤, r.Single (Chart.rank p (c.sub l)) ∧ Fintype.card r.cells ≤ stair p a := by
  induction a generalizing l with
  | zero =>
    have hx : c.sub l = ⊤ := index_eq_one.mp (by rwa [pow_zero] at ha)
    have hl : l = ⊤ := top_le_iff.mp (c.reflect le_top le_rfl (hx.symm ▸ le_top))
    subst l
    refine ⟨(Short.singleton ⊤).rule,?_,?_⟩
    · rw [Chart.rank,c.top,index_top,Nat.log_of_lt hp.out.one_lt,Nat.cast_zero]
      exact Short.zero _
    · rw [Short.count _ le_rfl,stair]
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
    · refine (glue_bound hl le_top anti A B (fun y => (c.atom hl hz grp y).count (base y))
        (fun y => (hB y).2)).trans ?_
      rw [one_mul,stair]
      exact Nat.mul_le_mul_right _ (complement_bound c grp hl hz ha)

end Bounds

end
end CommutingLifts.LieVertices.Small
