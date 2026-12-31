module

public import CommutingLifts.LieVerticesStandardColumnsDominance
public import CommutingLifts.LieVerticesPolytabloidAlternator

/-!
# The column operator vanishes unless the shape dominates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

/-- An odd involution fixing a vector pairs off the alternating sum over the
column group in any module. -/
theorem odd_zero {M : Type} [AddCommGroup M] [Module K M] [Module (GroupRing K n) M]
    [IsScalarTower K (GroupRing K n) M] (v : M) (q : t.colGroup)
    (hn : q ≠ 1) (hs : q * q = 1) (he : Equiv.Perm.sign q.val = -1)
    (hf : monomial K q.val • v = v) : t.alt K • v = 0 := by
  have he' : eps K q.val = -1 := by simp [eps, he]
  rw [alt, sum_smul]
  apply Finset.sum_involution (fun c _ => c * q)
  · intro c _
    rw [Subgroup.coe_mul, eps_mul, he', mul_neg_one, neg_smul]
    unfold monomial at *
    rw [map_mul, neg_smul, smul_assoc, smul_assoc, mul_smul, hf, add_neg_cancel]
  · exact fun c _ _ h => hn (mul_left_cancel (h.trans (mul_one c).symm))
  · exact fun _ _ => mem_univ _
  · intro c _
    rw [mul_assoc, hs, mul_one]

variable (u : Tableau n)

/-- A repeated row-column intersection yields a transposition in the
column group of `t` fixing the corresponding tabloid of shape `u`. -/
theorem alt_delta_zero (g : Sn n) (hg : ¬ t.Transverse u g) :
    t.alt K • u.delta K (u.tab g) = 0 := by
  obtain ⟨x, y, h, hn⟩ := Function.not_injective_iff.mp hg
  have hr : Equiv.swap x y ∈ u.rowGroup := swap_mem (congrArg Prod.fst h)
  have hc : Equiv.swap (g x) (g y) ∈ t.colGroup := swap_mem (congrArg Prod.snd h)
  have hne := g.injective.ne hn
  refine t.odd_zero K _ ⟨_, hc⟩ ?_ (Subtype.ext (Equiv.swap_mul_self _ _))
    (Equiv.Perm.sign_swap hne) ?_
  · intro hq
    have he : Equiv.swap (g x) (g y) = (1 : Sn n) := congrArg Subtype.val hq
    exact hne (by simpa using (Equiv.Perm.congr_fun he (g x)).symm)
  · rw [u.smul_delta]
    apply congrArg (u.delta K)
    change Equiv.swap (g x) (g y) • u.tab g = _
    rw [u.smul_tab, Equiv.swap_apply_apply, inv_mul_cancel_right]
    exact QuotientGroup.mk_mul_of_mem g hr

theorem alt_zero_of_not_dominates (hw : Antitone t.width) (hd : ¬t.Dominates u)
    (v : u.Space K) : t.alt K • v = 0 := by
  rw [← u.expansion v, smul_sum]
  apply sum_eq_zero
  intro a _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  have hg : ¬ t.Transverse u g := fun he => hd (t.dominates_of_transverse u hw he)
  rw [smul_comm]
  change u.coords K v (u.tab g) • t.alt K • u.delta K (u.tab g) = 0
  rw [t.alt_delta_zero K u g hg, smul_zero]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
