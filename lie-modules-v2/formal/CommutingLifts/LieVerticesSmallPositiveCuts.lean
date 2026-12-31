module

public import CommutingLifts.LieVerticesSmallStair

/-!
# Positive hyperplane cuts for elementary abelian groups

For a lower subgroup L in a hyperplane H, adjoin any one element
outside H. The resulting subgroup covers L, so it meets H in L.
Transport this argument through the subgroup chart.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Flags Flags.Chart Subgroup
open scoped Flags.Complement

namespace Bounds

variable {P : Type} [CommGroup P] {p : ℕ} [hp : Fact p.Prime]

theorem adjoin_outside (hexp : ∀ g : P, g^p = 1) {L H : Subgroup P}
    (hl : L ≤ H) (hne : H ≠ ⊤) :
    ∃ Y : Subgroup P, L ≤ Y ∧ ¬Y ≤ H ∧ Y ⊓ H = L := by
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hne)
  let Y := L ⊔ zpowers g
  have hy : L ≤ Y := le_sup_left
  have ht : ¬Y ≤ H := fun he => hg (he ((show zpowers g ≤ Y from le_sup_right) (mem_zpowers g)))
  have hd : L.relIndex Y ∣ p := by
    unfold Y
    rw [relIndex_sup_left]
    refine (relIndex_dvd_card _ _).trans ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one (hexp _)
  have hv := relIndex_mul_relIndex L (Y ⊓ H) Y (le_inf hy hl) inf_le_left
  rw [← hv] at hd
  have hu := (Nat.dvd_prime hp.out).mp ((dvd_mul_right _ _).trans hd)
  refine ⟨Y,hy,ht,le_antisymm ?_ (le_inf hy hl)⟩
  rcases hu with h | h
  · exact relIndex_eq_one.mp h
  · rw [h] at hd
    have he : (Y ⊓ H).relIndex Y = 1 := by
      apply Nat.eq_one_of_dvd_one
      apply (mul_dvd_mul_iff_left hp.out.ne_zero).mp
      rwa [mul_one]
    exact (ht ((relIndex_eq_one.mp he).trans inf_le_right)).elim

variable {D : Type} [Lattice D] [OrderTop D] {l z : D} (c : Chart P l)

theorem realize_complement {Y : Subgroup P} (hl : l ≤ z) (hz : IsCoatom (c.sub z))
    (hy : c.sub l ≤ Y) (ht : ¬Y ≤ c.sub z) (he : Y ⊓ c.sub z = c.sub l) :
    Nonempty (Flags.Complement l z ⊤) := by
  obtain ⟨u,hu,rfl⟩ := c.realizes Y hy
  refine ⟨u,?_,?_⟩
  · have hlt : c.sub z < c.sub (u ⊔ z) :=
      lt_of_le_not_ge (c.mono le_sup_right) (fun h => ht ((c.mono le_sup_left).trans h))
    apply top_le_iff.mp
    apply c.reflect le_top (hl.trans le_sup_right)
    rw [hz.2 _ hlt]
    exact le_top
  · exact le_antisymm (c.reflect (le_inf hu hl) le_rfl ((c.meet u z).trans he).le)
      (le_inf hu hl)

theorem positive_cut (hexp : ∀ g : P, g^p = 1) (hl : l ≤ z) (hz : IsCoatom (c.sub z)) :
    Nonempty (Flags.Complement l z ⊤) := by
  obtain ⟨Y,hy,ht,he⟩ := adjoin_outside hexp (c.mono hl) hz.1
  exact realize_complement c hl hz hy ht he

end Bounds

end
end CommutingLifts.LieVertices.Small
