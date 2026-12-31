module

public import CommutingLifts.LieVerticesPolytabloidSigned

/-!
# The column alternator has one-dimensional image in every characteristic
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

theorem alt_orbit (d : t.colGroup) :
    t.alt K • t.delta K (t.tab d.val) = eps K d.val • t.poly K := by
  rw [t.alt_delta, t.poly_eq, smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight d)
  intro c
  change _ = eps K d.val • eps K (c.val * d.val) • t.delta K (t.tab (c.val * d.val))
  rw [t.smul_tab, eps_mul, mul_comm (eps K c.val), smul_smul, ← mul_assoc, eps_sq, one_mul]

/-- Pair terms, so that cancellation remains valid in characteristic two. -/
theorem alt_cancel (a : t.Tabloid) (q : t.colGroup) (hn : q ≠ 1) (hs : q * q = 1)
    (he : Equiv.Perm.sign q.val = -1) (hf : q.val • a = a) :
    t.alt K • t.delta K a = 0 := by
  have he' : eps K q.val = -1 := by simp [eps, he]
  rw [t.alt_delta]
  apply Finset.sum_involution (fun c _ => c * q)
  · intro c _
    rw [Subgroup.coe_mul, mul_smul, hf, eps_mul, he', mul_neg_one, neg_smul, add_neg_cancel]
  · intro c _ _ h
    exact hn (mul_left_cancel (h.trans (mul_one c).symm))
  · exact fun _ _ => mem_univ _
  · intro c _
    rw [mul_assoc, hs, mul_one]

theorem alt_line (a : t.Tabloid) :
    t.alt K • t.delta K a ∈ Submodule.span K {t.poly K} := by
  rcases t.tabloid_cases a with ⟨d, rfl⟩ | ⟨q, hn, hs, he, hf⟩
  · exact Submodule.mem_span_singleton.mpr ⟨_, (t.alt_orbit K d).symm⟩
  · rw [t.alt_cancel K a q hn hs he hf]
    exact Submodule.zero_mem _

variable {K}

/-- The coefficient is the ordinary tabloid pairing, without a scalar factor. -/
theorem alt_smul (u : t.Space K) :
    t.alt K • u = t.pair (t.poly K) u • t.poly K := by
  have h : t.alt K • u ∈ Submodule.span K {t.poly K} := by
    rw [← t.expansion u, smul_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [smul_comm]
    exact Submodule.smul_mem _ _ (t.alt_line K a)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h
  have ha : t.pair (t.poly K) u = b := by
    rw [← t.alt_base, ← hb, map_smul, Pi.smul_apply, t.poly_base, smul_eq_mul, mul_one]
  rw [ha, hb]

theorem alt_range (K : Type) [Field K] :
    (Algebra.lsmul K K (t.Space K) (t.alt K)).range = Submodule.span K {t.poly K} := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, (t.alt_smul u).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = t.poly K)
    exact ⟨t.delta K (t.tab 1), rfl⟩

theorem alt_rank (K : Type) [Field K] :
    finrank K (Algebra.lsmul K K (t.Space K) (t.alt K)).range = 1 := by
  rw [t.alt_range]
  exact finrank_span_singleton (t.poly_ne_zero K)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
