module

public import CommutingLifts.LieVerticesSmallTwoOrders
public import CommutingLifts.LieVerticesSmallExceptions
public import CommutingLifts.LieVerticesSmallTransitive

/-!
# A single rank-one comparison suffices for the full table

The conditional step is precisely a comparison of projective
occurrences of the Lie ideal in degree n/p with occurrences at one
free order-p subgroup. No other rank is an input. For d > 1 only
nonemptiness in degree at least five is used.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual Selected

variable {K ι : Type} [Field K] [Fintype ι] {n p d m : ℕ}
    [hp : Fact p.Prime] [CharP K p] (D : Parts K (Sn n) (lie K n) ι)

theorem table_one_row (hd : 1 ≤ d) (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m)
    {P : Subgroup (Sn n)} (ha : Nat.card P = p)
    (hr : Row K (p^(d-1)*m) (D.Occurs P)) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) ↔ table p n d m := by
  by_cases ht : d = 1
  · subst d
    rw [Nat.sub_self,pow_zero,one_mul] at hr
    have hpos : 1 ≤ n := hn.symm ▸ Nat.mul_pos (pow_pos hp.out.pos _) hm
    obtain ⟨i,hi⟩ := hr.top_present p hm hpm
    have hg : IsPGroup p P := IsPGroup.of_card (ha.trans (pow_one p).symm)
    have hs := necessary K hg hpos (D.summandRet i) (D.indecomp i) hi
    let Q : Fin 1 → Subgroup (Sn n) := fun _ => P
    have ho (j : Fin 1) : Nat.card (Q j) = p^(1-j.val) := by
      rw [show j.val = 0 by omega,Nat.sub_zero,pow_one]
      exact ha
    apply table_from_comparisons D hd hm hpm hn Q ho (fun _ => hs)
    intro j
    rw [show j.val = 0 by omega,pow_zero,one_mul]
    exact hr
  · apply higher_rank_table D (by omega) hm hpm hn
    intro hs
    exact ⟨P,ha,hr.present.mpr ((has_projective_iff K p (by omega)).mpr (.inr hs))⟩

theorem order_p_representative (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : n = p^d*m) :
    ∃ P : Subgroup (Sn n), Nat.card P = p ∧ Supported P (Letter n) p ∧
      Nat.card (Index P (Letter n)) = p^(d-1)*m := by
  have ht : 1 ≤ p^(d-1)*m := Nat.mul_pos (pow_pos hp.out.pos _) hm
  have he : n = p^1*(p^(d-1)*m) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd,← hn]
  obtain ⟨P,hs,ha⟩ := FreeAction.free_copies ht he
  refine ⟨P,ha.trans (pow_one p),hs,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 1)
  rw [← ha,FreeAction.orbit_product hs,ha]
  exact he

theorem rank_one_suffices (hd : 1 ≤ d) (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m)
    (hr : ∀ P : Subgroup (Sn n), Nat.card P = p → Supported P (Letter n) p →
      Nat.card (Index P (Letter n)) = p^(d-1)*m → Row K (p^(d-1)*m) (D.Occurs P)) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) ↔ table p n d m := by
  obtain ⟨P,ha,hs,ht⟩ := order_p_representative hd hm hn
  exact table_one_row D hd hm hpm hn ha (hr P ha hs ht)

end
end CommutingLifts.LieVertices.Small
