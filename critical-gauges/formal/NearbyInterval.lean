import NearbyForward

/-! Overlap and compactness give all intermediate values. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {L e : ℝ} {g : Point → ℝ}

theorem child (s : Small z) (r : Reading s.limitSet g L) (i : Bool) :
    Reading s.limitSet (g ∘ act z [i]) ((61/100)*L) :=
  r.comp _ (s.step i) (fun x y => by simpa using s.dist_word [i] x y) (s.forward i)

theorem reach_values (s : Small z) (r : Reading s.limitSet g L) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc (g 0) (g s.tip)) :
    ∃ x ∈ s.limitSet, dist t (g x) ≤ (61/100)^n * (L * dist 0 s.tip) := by
  induction n generalizing g L with
  | zero =>
    refine ⟨0,s.start,?_⟩
    have b := r.bound 0 s.start s.tip s.finish
    rw [Real.dist_eq, abs_le] at b
    rw [Real.dist_eq, abs_le, pow_zero, one_mul]
    rcases ht with ⟨a,c⟩
    constructor <;> linarith only [a,c,b]
  | succ n ih =>
    have bc := r.inc _ (s.step true s.start) _ (s.step false s.finish) s.overlap
    by_cases u : t ≤ g (act z [false] s.tip)
    · have j : t ∈ Icc ((g ∘ act z [false]) 0) ((g ∘ act z [false]) s.tip) := by
        simpa only [Function.comp_apply,origin,mem_Icc] using And.intro ht.1 u
      obtain ⟨x,hx,d⟩ := ih (child s r false) j
      refine ⟨_,s.step false hx,d.trans_eq ?_⟩
      rw [pow_succ]
      ring
    have j : t ∈ Icc ((g ∘ act z [true]) 0) ((g ∘ act z [true]) s.tip) := by
      have a := bc.le.trans (le_of_not_ge u)
      simpa only [Function.comp_apply,tip_fixed,mem_Icc] using And.intro a ht.2
    obtain ⟨x,hx,d⟩ := ih (child s r true) j
    refine ⟨_,s.step true hx,d.trans_eq ?_⟩
    rw [pow_succ]
    ring

theorem cover_interval (s : Small z) (r : Reading s.limitSet g L) :
    Icc (g 0) (g s.tip) ⊆ g '' s.limitSet := by
  intro t ht
  rw [← (s.compact.image_of_continuousOn r.continuous).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 61/100)
    (by norm_num)).mul_const (L*dist 0 s.tip)
  rw [zero_mul] at a
  obtain ⟨n,d⟩ := (a.eventually (gt_mem_nhds he)).exists
  obtain ⟨x,hx,b⟩ := reach_values s r n t ht
  exact ⟨g x,⟨x,hx,rfl⟩,b.trans_lt d⟩

theorem rise_margin (s : Small z) (he : 0 < e) (r : Rises s.limitSet g e)
    {x : Point} (hx : x ∈ s.limitSet) :
    g 0 + e/2 ≤ g (act z [false,true] x) ∧ g (act z [false,true] x) + e/2 ≤ g s.tip := by
  have a := s.margin hx
  have b := s.maps [false,true] hx
  have c := s.forward_of_gap s.start b (le_trans (by norm_num) a.1)
  have d := s.forward_of_gap b s.finish (le_trans (by norm_num) a.2)
  constructor
  · linarith only [r _ s.start _ b c,mul_le_mul_of_nonneg_left a.1 he.le]
  linarith only [r _ b _ s.finish d,mul_le_mul_of_nonneg_left a.2 he.le]

theorem smooth_lip (s : Small z) (d : ContDiff ℝ ∞ g) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ s.limitSet, ∀ y ∈ s.limitSet, dist (g x) (g y) ≤ L * dist x y := by
  obtain ⟨L,pl,b⟩ := tensor_cap d 1
  refine ⟨L+1,by positivity,?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  refine convex_Q.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => d.differentiable (by simp) z) ?_ (s.sub hy).1.1 (s.sub hx).1.1
  intro z hz
  rw [← norm_iteratedFDeriv_one]
  exact (b z hz).trans (by linarith)

end Critical.Cantor.Near
end
