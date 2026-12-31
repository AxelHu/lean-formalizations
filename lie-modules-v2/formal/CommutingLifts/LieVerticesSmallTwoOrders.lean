module

public import CommutingLifts.LieVerticesSmallHighest
public import CommutingLifts.LieVerticesSmallForcedTop

/-!
# Two different vertex orders detect decomposability

For d greater than one only existence at rank one is needed:
the highest rank is already represented. For quotient degree at
most four, the matching bound instead removes all lower ranks.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module Selected Flags.Partition

theorem two_orders {K G M ι : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [FiniteDimensional K M] [Fintype ι] (D : Parts K G M ι) {P Q : Subgroup G}
    (hp : P ≠ ⊥) (hq : Q ≠ ⊥) (hne : Nat.card P ≠ Nat.card Q)
    (hc : Nonempty (D.Occurs P)) (hd : Nonempty (D.Occurs Q)) :
    ¬Indecomposable (MonoidAlgebra K G) (projectiveFreePart D) := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  intro h
  have hu := Fintype.card_le_one_iff_subsingleton.mp ((projectiveFreePart_iff D).mp h).le
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hj⟩ := hd
  have he : i = j := congrArg (fun x : Nonprojects D => x.val)
    (hu.elim ⟨i,Representatives.not_projective D hp hi⟩
      ⟨j,Representatives.not_projective D hq hj⟩)
  subst j
  exact hne (vertex_card_eq (D.prim i).idem ((D.vertex_iff _ i).mp hi)
    ((D.vertex_iff _ i).mp hj))

variable {K ι : Type} [Field K] [Fintype ι] {n p d m : ℕ}
    [hp : Fact p.Prime] [CharP K p] (D : Parts K (Sn n) (lie K n) ι)

theorem lower_order (hd : 1 < d) (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m)
    {P : Subgroup (Sn n)} (ha : Nat.card P = p) (hc : Nonempty (D.Occurs P)) :
    ¬Indecomposable (GroupRing K n) (projectiveFreePart D) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  obtain ⟨Q,i,_,he,hi⟩ := highest_vertex D hm hpm hn
  have hlt : p < p^d := by simpa using pow_right_strictMono₀ hp.out.one_lt hd
  have ha' : 1 < Nat.card P := ha.symm ▸ hp.out.one_lt
  have he' : 1 < Nat.card Q := he.symm ▸ hp.out.one_lt.trans hlt
  have hp' : P ≠ ⊥ := fun h => by rw [h] at ha'; simp at ha'
  have hq' : Q ≠ ⊥ := fun h => by rw [h] at he'; simp at he'
  exact two_orders D hp' hq' (by rw [ha,he]; exact hlt.ne) hc ⟨i,hi⟩

theorem higher_rank_table (hd : 1 < d) (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m)
    (hc : 5 ≤ p^(d-1)*m → ∃ P : Subgroup (Sn n), Nat.card P = p ∧ Nonempty (D.Occurs P)) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) ↔ table p n d m := by
  have ht : 1 ≤ d-1 := by omega
  rw [table_iff hp.out hd.le hm hn]
  by_cases hs : p^(d-1)*m ≤ 4
  · have hle : 2*m ≤ p^(d-1)*m := by
      apply Nat.mul_le_mul_right
      exact hp.out.two_le.trans (by simpa using Nat.pow_le_pow_right hp.out.pos ht)
    have hlow : m ≤ 2 := by omega
    have hr (i : ℕ) (_ : 1 ≤ i) (hi : i < d) : p^i*m < 5 := by
      have hi' : p^i*m ≤ p^(d-1)*m := Nat.mul_le_mul_right m
        (Nat.pow_le_pow_right hp.out.pos (by omega))
      omega
    exact iff_of_true (Bounds.small_indecomposable D hm hpm hn hs hd.le hlow)
      ⟨by omega,hr⟩
  · obtain ⟨P,ha,h⟩ := hc (by omega)
    exact iff_of_false (lower_order D hd hm hpm hn ha h)
      (fun he => hs (Nat.le_of_lt_succ (he.2 _ ht (by omega))))

end
end CommutingLifts.LieVertices.Small
