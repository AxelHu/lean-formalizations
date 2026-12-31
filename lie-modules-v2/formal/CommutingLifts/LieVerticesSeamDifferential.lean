module
public import CommutingLifts.LieVerticesSeamSigns

/-!
# The cochain pairing across a fixed lattice point and its graded Leibniz rule
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags

variable {D : Type} [PartialOrder D] {l m r : D} {K : Type} [Field K]

namespace Cut

variable [Fintype D]

abbrev d (K : Type) [Field K] (l r : D) := lin (coboundary K l r)

abbrev Z (K : Type) [Field K] (l r : D) := LinearMap.ker (d K l r)

abbrev H (K : Type) [Field K] (l r : D) := Homology (d K l r)

theorem sum_cut (m : D) (f : Chain l r → K) (hf : ∀ x, m ∉ x.val → f x = 0) :
    ∑ x, f x = ∑ u : Chain l m, ∑ v : Chain m r, f (concat u v) := by
  rw [← Fintype.sum_prod_type']
  symm
  let t := univ.filter (fun x : Chain l r => m ∈ x.val)
  refine Eq.trans ?_ (sum_subset (show t ⊆ univ from subset_univ _)
    (fun x _ h => hf x (fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩))))
  apply sum_bij (fun p _ => concat p.1 p.2)
  · exact fun p _ => mem_filter.mpr ⟨mem_univ _,seam _ _⟩
  · intro p _ q _ e
    obtain ⟨a,b⟩ := concat_mono (show (concat p.1 p.2).val ⊆ (concat q.1 q.2).val by rw [e])
    obtain ⟨c,d'⟩ := concat_mono (show (concat q.1 q.2).val ⊆ (concat p.1 p.2).val by rw [e])
    exact Prod.ext (Subtype.ext (Subset.antisymm a c)) (Subtype.ext (Subset.antisymm b d'))
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact ⟨(lower x h,upper x h),mem_univ _,recover x h⟩
  · exact fun _ _ => rfl

omit [Fintype D] in
def stitch (f : Chain l m → K) (g : Chain m r → K) (x : Chain l r) : K :=
  if h : m ∈ x.val then f (lower x h) * g (upper x h) else 0

omit [Fintype D] in
theorem stitch_apply (f : Chain l m → K) (g : Chain m r → K)
    (x : Chain l m) (y : Chain m r) : stitch f g (concat x y) = f x * g y := by
  rw [stitch,dite_eq_left (seam x y),low_concat,high_concat]

theorem apply_d (x : Chain l r) (f : Chain l r → K) :
    d K l r f x = ∑ u, incidence K x.val u.val * f u := rfl

def flip (f : Chain l r → K) (x : Chain l r) : K := parity K x * f x

theorem leibniz (f : Chain l m → K) (g : Chain m r → K) :
    d K l r (stitch f g) = stitch (d K l m f) g + stitch (flip f) (d K m r g) := by
  ext x
  rw [apply_d, sum_cut m _ (by intro z hz; simp [stitch,hz])]
  by_cases hx : m ∈ x.val
  · obtain ⟨u,v,hv⟩ : ∃ u : Chain l m, ∃ v : Chain m r, x = concat u v :=
      ⟨_,_,(recover x hx).symm⟩
    subst x
    simp only [Pi.add_apply,stitch_apply,incidence_concat,add_mul,sum_add_distrib,
      ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,apply_d,flip,sum_mul,mul_sum]
    congr 1
    · apply sum_congr rfl
      intros
      ring
    · rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true]
      apply sum_congr rfl
      intros
      ring
  · have h (u : Chain l m) (v : Chain m r) :
        incidence K x.val (concat u v).val = 0 := by
      by_contra k
      exact hx (((incidence_ne K).mp k).sub (seam u v))
    simp [h,stitch,hx]
end Cut
end Flags

end LieVertices

end
end CommutingLifts
