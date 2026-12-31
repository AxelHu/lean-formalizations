module

public import CommutingLifts.LieVerticesLieFlags

/-!
# A degree bound on the hyperplane cuts

At a maximal-subgroup cut, the non-base elements of distinct
complements are disjoint and lie outside the hyperplane. Counting
these elements bounds the number of complements by the index
of the base inside the hyperplane, including nonnormal bases.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Flags Flags.Chart Subgroup
open scoped Flags.Complement

namespace Bounds

variable {D P : Type} [Lattice D] [OrderTop D] [Fintype D] [Group P] [Finite P]
    {l z : D} (c : Chart P l) {p : ℕ} [hp : Fact p.Prime]
    (grp : IsPGroup p P) (hl : l ≤ z) (hz : IsCoatom (c.sub z))

include grp hl hz

theorem count_outside :
    Nat.card (Flags.Complement l z ⊤) * ((p-1) * Nat.card (c.sub l)) ≤
      (p-1) * Nat.card (c.sub z) := by
  let U (y : Flags.Complement l z ⊤) := ((c.sub y.val : Set P) \ (c.sub l : Set P))
  let W := (Set.univ : Set P) \ (c.sub z : Set P)
  have outside (y : Flags.Complement l z ⊤) (u : U y) : u.val ∈ W := by
    refine ⟨Set.mem_univ _,fun h => u.property.2 ?_⟩
    change u.val ∈ c.sub l
    rw [← congrArg c.sub y.property.2,c.meet]
    exact ⟨u.property.1,h⟩
  let f : (Σ y, U y) → W := fun x => ⟨x.2.val,outside x.1 x.2⟩
  have hi : Function.Injective f := by
    rintro ⟨y,u⟩ ⟨t,v⟩ he
    have he' : u.val = v.val := congrArg (fun w : W => w.val) he
    have hy : y = t := by
      have h := c.atom hl hz grp y (y.val ⊓ t.val)
        (le_inf (base y) (base t)) inf_le_left
      rcases h with h | h
      · exfalso
        apply u.property.2
        change u.val ∈ c.sub l
        rw [← congrArg c.sub h,c.meet]
        exact ⟨u.property.1,he'.symm ▸ v.property.1⟩
      · exact c.anti hl hz grp _ _ (inf_eq_left.mp h)
    subst t
    exact congrArg (Sigma.mk y) (Subtype.ext he')
  have hc (y : Flags.Complement l z ⊤) : Nat.card (U y) = (p-1)*Nat.card (c.sub l) := by
    have h := (c.sub l).relIndex_mul_card (c.sub y.val)
    rw [inf_eq_left.mpr (c.mono (base y)),c.prime hl hz grp y] at h
    unfold U
    rw [Nat.card_coe_set_eq,Set.ncard_sdiff (show (c.sub l : Set P) ⊆ c.sub y.val
      from c.mono (base y)),← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    change Nat.card (c.sub y.val) - Nat.card (c.sub l) = _
    rw [← h,Nat.sub_mul,one_mul]
  have hw : Nat.card W = (p-1)*Nat.card (c.sub z) := by
    let := grp.isNilpotent
    have h := (c.sub z).index_mul_card
    rw [(grp.isCoatom_iff_index_eq_prime).mp hz] at h
    unfold W
    rw [Nat.card_coe_set_eq,Set.ncard_sdiff (Set.subset_univ _),Set.ncard_univ,
      ← Nat.card_coe_set_eq,← h,Nat.sub_mul,one_mul]
    rfl
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma,hw] at h
  simpa only [hc,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using h

theorem complement_bound {a : ℕ} (ha : (c.sub l).index = p^(a+1)) :
    Fintype.card (Flags.Complement l z ⊤) ≤ p^a := by
  have h := count_outside c grp hl hz
  rw [← mul_assoc,mul_comm _ (p-1),mul_assoc] at h
  have hh := Nat.le_of_mul_le_mul_left h (Nat.sub_pos_of_lt hp.out.one_lt)
  let := grp.isNilpotent
  have he := (c.sub l).index_mul_card.trans (c.sub z).index_mul_card.symm
  rw [ha,(grp.isCoatom_iff_index_eq_prime).mp hz,pow_succ',mul_assoc] at he
  rw [← Nat.eq_of_mul_eq_mul_left hp.out.pos he,Nat.card_eq_fintype_card] at hh
  exact Nat.le_of_mul_le_mul_right hh Nat.card_pos

end Bounds

end
end CommutingLifts.LieVertices.Small
