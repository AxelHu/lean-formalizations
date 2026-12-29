import NearbyStop

/-! Nonzero linear tangents with uniform operator bounds in the
chart. Marked readings have a fixed chord on every stopping line. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {z : Params}

variable {g : Point → ℝ} {e s : ℝ} {a : Point} {D : Point →L[ℝ] ℝ}
  {T : Point →L[ℝ] Point}

def atScale (z : Params) (w : Path) (n : ℕ) := (zoom n)⁻¹ • lin z w

def normal (z : Params) (g : Point → ℝ) (w : Path) (n : ℕ) :=
  view (g ∘ act z w) (g (act z w 0)) n

theorem lin_bound (k : Small z) {n : ℕ} {w : Path} (hw : Stop z n w) :
    atScale z w n ∈ closedBall 0 3 := by
  rw [mem_closedBall,dist_zero_right,atScale,norm_smul,norm_inv,
    Real.norm_of_nonneg (zoom_pos n).le,inv_mul_le_iff₀ (zoom_pos n)]
  linarith only [(k.operator w).2,hw.2]

theorem spread (k : Small z) (w : Path) :
    Forward (act z w 0) (act z w k.tip) ∧ spanX z w ≤ act z w k.tip 0 - act z w 0 0 := by
  constructor
  · induction w with
    | nil =>
      exact k.forward_of_gap k.start k.finish (by rw [act_nil,act_nil,Pi.zero_apply]; linarith only [k.tip_lower])
    | cons i w ih => exact k.forward i ih
  rw [← Pi.sub_apply,diff,sub_zero]
  have d := k.row_bounds w (k.dual w).1 (k.dual w).2 (k.sub k.finish).1.2
  exact (le_mul_of_one_le_right (k.span_pos w).le
    (by linarith only [k.tip_lower] : 1 ≤ k.tip 0)).trans d.1

theorem lower_chord (k : Small z)
    (rise : Rises k.limitSet (fun x => s*g x) e) (he : 0 < e)
    {w : Path} {n : ℕ} (hw : Stop z n w) :
    e/2 ≤ s * ((g (act z w k.tip)-g (act z w 0))/zoom n) := by
  obtain ⟨c,d⟩ := spread k w
  have b := rise _ (k.maps w k.start) _ (k.maps w k.finish) c
  rw [← mul_div_assoc,le_div_iff₀ (zoom_pos n)]
  linarith only [b,mul_le_mul_of_nonneg_left (hw.1.trans d) he.le]

theorem width_bound (k : Small z) {n : ℕ} {w : Path} (hw : Stop z n w)
    {x : Point} (hx : x ∈ k.limitSet) : dist (act z w x) (act z w 0) ≤ 9 * zoom n := by
  rw [dist_eq_norm,diff,sub_zero]
  have b := ((lin z w).le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (k.bounded hx) (norm_nonneg _))
  linarith only [b,(k.operator w).2,hw.2]

theorem lin_apply (z : Params) (w : Path) (x : Point) :
    lin z w x = act z w x - act z w 0 := by rw [diff,sub_zero]

theorem tangent_estimate (k : Small z) {n : ℕ} {w : Path} (hw : Stop z n w)
    {x : Point} (hx : x ∈ k.limitSet) {ε : ℝ} (ep : 0 < ε)
    (d : ‖g (act z w x) - g (act z w 0) - D (act z w x - act z w 0)‖ ≤
      (ε/18) * ‖act z w x - act z w 0‖)
    (c : dist (atScale z w n) T < ε / (6*(‖D‖+1))) :
    dist (normal z g w n x) ((D.comp T) x) ≤ ε := by
  have first : dist (normal z g w n x) (D (atScale z w n x)) ≤ ε/2 := by
    rw [normal,view,Function.comp_apply,atScale,ContinuousLinearMap.smul_apply,
      lin_apply,map_smul,smul_eq_mul,← div_eq_inv_mul,Real.dist_eq,
      ← sub_div,abs_div,abs_of_pos (zoom_pos n),div_le_iff₀ (zoom_pos n)]
    rw [Real.norm_eq_abs,← dist_eq_norm] at d
    exact d.trans ((mul_le_mul_of_nonneg_left (width_bound k hw hx)
      (show 0 ≤ ε/18 by positivity)).trans_eq (by ring))
  have second : dist (D (atScale z w n x)) ((D.comp T) x) ≤ ε/2 := by
    rw [ContinuousLinearMap.comp_apply,dist_eq_norm,← map_sub,
      ← ContinuousLinearMap.sub_apply]
    have q := (atScale z w n - T).le_opNorm x
    have b := k.bounded hx
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at c
    refine (D.le_opNorm _).trans ?_
    have a := mul_le_mul_of_nonneg_left
      (q.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))) (norm_nonneg D)
    linarith only [a,c,norm_nonneg (atScale z w n - T)]
  linarith only [first,second,dist_triangle (normal z g w n x)
    (D (atScale z w n x)) ((D.comp T) x)]

variable {w : ℕ → Path} {n : ℕ → ℕ}

theorem tangent_limit (k : Small z) (d : HasStrictFDerivAt g D a)
    (stop : ∀ j, Stop z (n j) (w j)) (deep : Tendsto n atTop atTop)
    (base : Tendsto (fun j => act z (w j) 0) atTop (𝓝 a))
    (lin : Tendsto (fun j => atScale z (w j) (n j)) atTop (𝓝 T))
    (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ k.limitSet, dist (normal z g (w j) (n j) x) ((D.comp T) x) ≤ ε := by
  obtain ⟨δ,dp,localD⟩ := Metric.eventually_nhds_iff.mp
    (d.isLittleO.bound (show 0 < ε/18 by positivity))
  filter_upwards [Metric.tendsto_nhds.mp base (δ/2) (by positivity),
    (zoom_limit.comp deep).eventually (gt_mem_nhds (show 0 < δ/18 by positivity)),
    Metric.tendsto_nhds.mp lin (ε/(6*(‖D‖+1))) (by positivity)] with j hj small close
  intro x hx
  apply tangent_estimate k (stop j) hx ep _ close
  apply localD (y := (act z (w j) x,act z (w j) 0))
  rw [Prod.dist_eq,max_lt_iff]
  change zoom (n j) < δ/18 at small
  refine ⟨?_,by linarith only [hj,dp]⟩
  linarith only [width_bound k (stop j) hx,small,hj,
    dist_triangle (act z (w j) x) (act z (w j) 0) a]

/-- Every sequence of marked observations admits a nonzero linear limit. -/
theorem tangent (k : Small z) (dg : SmoothAtK k.limitSet g) (mg : Marked k.limitSet g)
    (stop : ∀ j, Stop z (n j) (w j)) (deep : Tendsto n atTop atTop) :
    ∃ (L : Point →L[ℝ] ℝ) (φ : ℕ → ℕ), L ≠ 0 ∧ StrictMono φ ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ k.limitSet, dist (normal z g (w (φ j)) (n (φ j)) x) (L x) ≤ ε := by
  obtain ⟨a,ha,α,ia,ba⟩ := k.compact.tendsto_subseq (x := fun j => act z (w j) 0)
    (fun j => k.maps (w j) k.start)
  obtain ⟨D,d⟩ := dg a ha
  obtain ⟨T,_,β,ib,bt⟩ := (isCompact_closedBall (0 : Point →L[ℝ] Point) 3).tendsto_subseq
    (x := fun j => atScale z (w (α j)) (n (α j))) (fun j => lin_bound k (stop (α j)))
  let φ := α ∘ β
  have i : StrictMono φ := ia.comp ib
  have u := tangent_limit (w := w ∘ φ) (n := n ∘ φ) k d (fun j => stop (φ j))
    (deep.comp i.tendsto_atTop) (ba.comp ib.tendsto_atTop) bt
  refine ⟨D.comp T,φ,?_,i,u⟩
  intro eq
  obtain ⟨s,e,hs,he,h⟩ := mg
  obtain ⟨j,small⟩ := (u (e/4) (by positivity)).exists
  have upper := small _ k.finish
  rw [eq,ContinuousLinearMap.zero_apply,dist_zero_right,Real.norm_eq_abs] at upper
  let y := normal z g (w (φ j)) (n (φ j)) k.tip
  have lower : e/2 ≤ s*y := lower_chord k h he (stop (φ j))
  have b : s*y ≤ |y| := by simpa [abs_mul,hs] using le_abs_self (s*y)
  change |y| ≤ e/4 at upper
  linarith only [lower,b,upper,he]

end Critical.Cantor.Near
end
