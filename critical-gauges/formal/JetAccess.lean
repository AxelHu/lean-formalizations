import JetCone

/-! A uniform positive cone slope after normalizing on a prefix.
Undoing the scalar restores the actual slope of that reading. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree

variable {K : Set Point} {g : Point → ℝ} {N : ℕ} {e c C : ℝ}

theorem smooth_lip (k : Attractor K) (d : ContDiff ℝ ∞ g) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ y ∈ K, dist (g x) (g y) ≤ L * dist x y := by
  obtain ⟨L,pl,b⟩ := tensor_cap d 1
  refine ⟨L+1,by positivity,?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  refine convex_Q.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => d.differentiable (by simp) z) ?_ (kQ k hy) (kQ k hx)
  intro z hz
  rw [← norm_iteratedFDeriv_one]
  exact (b z hz).trans (by linarith)

theorem Steep.unscale {f : Point → ℝ} (p : 0 < c) (h : Steep K (c • f) e) :
    Steep K f (e/c) := by
  obtain ⟨s,hs,rise⟩ := h
  refine ⟨s,hs,?_⟩
  intro x hx y hy d
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  have a := rise x hx y hy d
  simp only [Pi.smul_apply,smul_eq_mul] at a
  linarith only [a]

theorem marked_part (k : Attractor K) (pN : 0 < N) (pc : 0 ≤ C) :
    ∃ J : ℕ, ∃ e : ℝ, 0 < e ∧ ∀ f, Controlled N C f → ∀ u : Path,
      ∃ (c : ℝ) (v : Path), 0 < c ∧ Band N C (c • (f ∘ word u)) ∧ v.length ≤ J ∧
        Steep K (f ∘ word (u++v)) (e/c) := by
  obtain ⟨J,e,pe,access⟩ := cone_access k pN pc
  refine ⟨J,e,pe,?_⟩
  intro f ctrl u
  obtain ⟨c,p,b⟩ := ctrl u
  obtain ⟨v,l,h⟩ := access _ b
  refine ⟨c,v,p,b,l,?_⟩
  rw [Quad.append]
  exact Steep.unscale p h

theorem reaches (k : Attractor K) (pN : 0 < N) (pc : 0 ≤ C) (d : ContDiff ℝ ∞ g)
    (ctrl : Controlled N C g) : Reach K g := by
  obtain ⟨J,e,pe,part⟩ := marked_part k pN pc
  refine ⟨J,?_⟩
  intro w
  obtain ⟨c,v,p,_,l,s,ps,rise⟩ := part g ctrl w
  have smooth := d.comp (smooth_word (w++v))
  obtain ⟨L,pl,lip⟩ := smooth_lip k smooth
  refine ⟨v,l,?_,⟨s,e/c,ps,div_pos pe p,rise⟩,_,bounded_of_lip k pl.le lip⟩
  exact fun _ _ => ⟨_,smooth.hasStrictFDerivAt (by simp)⟩

theorem positive_diameter (k : Attractor K) (smooth : ContDiff ℝ ∞ g)
    (a : Reach K g) : 0 < diam (g '' K) := by
  obtain ⟨_,hit⟩ := a
  obtain ⟨w,_,_,⟨s,e,_,pe,r⟩,_⟩ := hit []
  have h := r _ k.start _ k.finish (by norm_num [Forward,endPoint,abs_le])
  have gap : 0 < endPoint 0 - (0 : Point) 0 := by norm_num [endPoint]
  have ne : g (word w endPoint) ≠ g (word w 0) := by
    intro eq
    simp only [List.nil_append,Function.comp_apply,eq,sub_self] at h
    exact not_le.mpr (mul_pos pe gap) h
  exact Metric.diam_pos ⟨_,⟨_,k.in_word w k.finish,rfl⟩,_,⟨_,k.in_word w k.start,rfl⟩,ne⟩
    (k.compact.image smooth.continuous).isBounded

end Critical.Cantor.Jets
end
