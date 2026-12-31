module

public import CommutingLifts.LieVerticesSmallOccurrenceBound
public import CommutingLifts.LieVerticesSmallCoverage

/-!
# Rows below the threshold

The dimension estimate alone removes every row with at most four
orbits and orbit count divisible by p. If at most two orbits
remain, the entire row has at most one occurrence.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual Module

namespace Bounds

variable {K ι : Type} [Field K] [Fintype ι] {n p t d m : ℕ}
    [Fact p.Prime] [CharP K p] {P : Subgroup (Sn n)}
    (D : Parts K (Sn n) (lie K n) ι)

theorem thin_unique (grp : IsPGroup p P) (hn : 1 ≤ n) (hs : Supported P (Letter n) p)
    (ht : Nat.card (Index P (Letter n)) = t) (h : t ≤ 2) :
    Subsingleton (D.Occurs P) := by
  have he := occurrence_bound D grp hn hs ht
  have hp : p.Prime := Fact.out
  have ha : (t-1).factorial = 1 := by
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl <;> rfl
  rw [ha] at he
  exact Fintype.card_le_one_iff_subsingleton.mp
    ((Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)).trans he)

theorem thin_empty (grp : IsPGroup p P) (hn : 1 ≤ n) (hs : Supported P (Letter n) p)
    (ht : Nat.card (Index P (Letter n)) = t) (h : t ≤ 4) (hd : p ∣ t) :
    IsEmpty (D.Occurs P) := by
  have he := occurrence_bound D grp hn hs ht
  have ht' : 1 ≤ t := by
    have horb := FreeAction.orbit_product hs
    rw [ht] at horb
    by_contra! h'
    rw [show t = 0 by omega,mul_zero] at horb
    omega
  constructor
  intro x
  have hpos := Fintype.card_pos_iff.mpr ⟨x⟩
  exact (small_sylow Fact.out ht' h hd).not_ge ((Nat.le_mul_of_pos_right _ hpos).trans he)

theorem forced_order (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m)
    (ht : p^(d-1)*m ≤ 4) (grp : IsPGroup p P) (hbot : P ≠ ⊥)
    (ho : D.Occurs P) :
    Supported P (Letter n) p ∧ Nat.card P = p^d ∧ Nat.card (Index P (Letter n)) = m := by
  have hp : p.Prime := Fact.out
  have hpos : 1 ≤ n := hn.symm ▸ Nat.mul_pos (pow_pos hp.pos _) hm
  have hs := necessary K grp hpos (D.summandRet ho.val) (D.indecomp ho.val) ho.property
  obtain ⟨a,ha⟩ := grp.exists_card_eq
  have hlo : 0 < a := by
    have h := Subgroup.card_lt_of_lt (bot_lt_iff_ne_bot.mpr hbot)
    by_contra! h'
    rw [ha,show a = 0 by omega,pow_zero] at h
    simp at h
  have hhi := rank_bound hp hpm hn (a := a) (ha ▸ FreeAction.order_divides hs)
  have hi : Nat.card (Index P (Letter n)) = p^(d-a)*m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a)
    rw [← mul_assoc (p^a) (p^(d-a)) m,← pow_add,Nat.add_sub_of_le hhi,← hn,← ha,
      FreeAction.orbit_product hs]
  have he : a = d := by
    by_contra h
    have hl := Nat.mul_le_mul_right m
      (pow_le_pow_right₀ hp.one_le (show d-a ≤ d-1 by omega))
    have hd : p ∣ p^(d-a)*m :=
      dvd_mul_of_dvd_left (dvd_pow_self p (show d-a ≠ 0 by omega)) _
    exact (thin_empty D grp hpos hs hi (hl.trans ht) hd).false ho
  rw [he,Nat.sub_self,pow_zero,one_mul] at hi
  exact ⟨hs,he ▸ ha,hi⟩

end Bounds

end
end CommutingLifts.LieVertices.Small
