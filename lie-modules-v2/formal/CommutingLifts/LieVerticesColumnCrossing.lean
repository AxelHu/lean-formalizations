module
public import CommutingLifts.LieVerticesColumnSwap
public import CommutingLifts.LieVerticesLabelsClassification

/-!
# Column markers on the actual simple tabloid quotients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Adjacent Equiv Polytabloid

variable {K : Type} [Field K] {n : ℕ} {e : Profile} (t : Tableau n)

def Cross (e : Profile) (g : Sn n) :=
  Function.Injective fun x => (t.row x, start (depth e) (idx (g x)))

theorem kill_row (K : Type) [Field K] (he : Depth (depth e) n) (g : Sn n)
    (hg : ¬Cross t e g) : alternatingElt K n e • t.delta K (t.tab g) = 0 := by
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hg
  have hr : swap x y ∈ t.rowGroup := Tableau.swap_mem (congrArg Prod.fst hxy)
  have hs := g.injective.ne hne
  refine paired_zero _ (swap (g x) (g y)) ?_ (swap_mul_self _ _)
    (swap_right K he hs (congrArg Prod.snd hxy)) ?_
  · intro h
    exact hs (by simpa using (Perm.congr_fun h (g x)).symm)
  · rw [t.smul_delta]
    apply congrArg (t.delta K)
    change swap (g x) (g y) • t.tab g = _
    rw [t.smul_tab,swap_apply_apply,inv_mul_cancel_right]
    exact QuotientGroup.mk_mul_of_mem g hr

theorem kill_all (K : Type) [Field K] (he : Depth (depth e) n)
    (h : ∀ g, ¬ Cross t e g) (v : t.Space K) : alternatingElt K n e • v = 0 := by
  rw [← t.expansion v,smul_sum]
  apply sum_eq_zero
  intro a _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
  rw [smul_comm]
  change t.coords K v (t.tab g) • alternatingElt K n e • t.delta K (t.tab g) = 0
  rw [kill_row t K he _ (h g),smul_zero]

theorem kill_quot {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (T : Submodule R S) (a : R) (ha : ∀ x : M, a • x = 0)
    (v : S ⧸ T) : a • v = 0 := by
  obtain ⟨w,rfl⟩ := T.mkQ_surjective v
  have hz : a • w = 0 := Subtype.ext (ha w.val)
  rw [← map_smul, hz, map_zero]

theorem crossed (he : Depth (depth e) n) {v : t.SimpleQuot K}
    (hv : alternatingElt K n e • v ≠ 0) : ∃ g, Cross t e g := by
  by_contra! h
  exact hv (kill_quot (t.specht K) (t.radical K) _ (kill_all t K he h) v)

theorem nonzero {d : ℕ} (f : GroupRing K n →ₐ[K] Mat K d) {a : GroupRing K n}
    (h : (f a).rank = 1) : ∃ v : Space f, a • v ≠ 0 := by
  by_contra! hz
  have he : Algebra.lsmul K K (Space f) a = 0 := LinearMap.ext hz
  have hr := (rank f a).trans h
  rw [he] at hr
  rw [LinearMap.range_zero,finrank_bot] at hr
  exact Nat.zero_ne_one hr

theorem vanish {d : ℕ} {f : GroupRing K n →ₐ[K] Mat K d} {a : GroupRing K n}
    (h : f a = 0) (x : Space f) : a • x = 0 := by
  apply (coords f).injective
  rw [coords_smul,h, Matrix.zero_mulVec,map_zero]

end Packed

end LieVertices

end
end CommutingLifts
