import ReadingLinear
import ReadingShift

/-! Tangents along stopping lines are genuine nonzero linear maps.
Only a strict derivative at points of K and one marked chord cone are used. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

variable {K : Set Point} {g : Point → ℝ} {a : Point} {D : Point →L[ℝ] ℝ}
  {T : Point →L[ℝ] Point}

def SmoothAtK (K : Set Point) (g : Point → ℝ) :=
  ∀ z ∈ K, ∃ L : Point →L[ℝ] ℝ, HasStrictFDerivAt g L z

def normal (g : Point → ℝ) (w : Path) (n : ℕ) :=
  view (g ∘ word w) (g (word w 0)) n

theorem width_bound (k : Attractor K) {n : ℕ} {w : Path} (hw : Stop n w)
    {x : Point} (hx : x ∈ K) : dist (word w x) (word w 0) ≤ 9 * zoom n := by
  have b := mul_le_mul_of_nonneg_left (k.bounded x hx) (size_pos w).le
  linarith only [diameter w x 0,b,hw.2]

theorem tangent_estimate (k : Attractor K) {n : ℕ} {w : Path} (hw : Stop n w)
    {x : Point} (hx : x ∈ K) {ε : ℝ} (ep : 0 < ε)
    (d : ‖g (word w x) - g (word w 0) - D (word w x - word w 0)‖ ≤
      (ε/18) * ‖word w x - word w 0‖)
    (c : dist (atScale w n) T < ε / (6*(‖D‖+1))) :
    dist (normal g w n x) ((D.comp T) x) ≤ ε := by
  have first : dist (normal g w n x) (D (atScale w n x)) ≤ ε/2 := by
    rw [normal,view,Function.comp_apply,atScale,ContinuousLinearMap.smul_apply,
      partLin_apply,map_smul,smul_eq_mul,← div_eq_inv_mul,Real.dist_eq,
      ← sub_div,abs_div,abs_of_pos (zoom_pos n),div_le_iff₀ (zoom_pos n)]
    rw [Real.norm_eq_abs,← dist_eq_norm] at d
    exact d.trans ((mul_le_mul_of_nonneg_left (width_bound k hw hx)
      (show 0 ≤ ε/18 by positivity)).trans_eq (by ring))
  have second : dist (D (atScale w n x)) ((D.comp T) x) ≤ ε/2 := by
    rw [ContinuousLinearMap.comp_apply,dist_eq_norm,← map_sub,
      ← ContinuousLinearMap.sub_apply]
    have q := (atScale w n - T).le_opNorm x
    have b := k.bounded x hx
    rw [dist_zero_right] at b
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at c
    refine (D.le_opNorm _).trans ?_
    have a := mul_le_mul_of_nonneg_left
      (q.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))) (norm_nonneg D)
    linarith only [a,c,norm_nonneg (atScale w n - T)]
  linarith only [first,second,dist_triangle (normal g w n x)
    (D (atScale w n x)) ((D.comp T) x)]

variable {w : ℕ → Path} {n : ℕ → ℕ}

theorem tangent_limit (k : Attractor K) (d : HasStrictFDerivAt g D a)
    (stop : ∀ j, Stop (n j) (w j)) (deep : Tendsto n atTop atTop)
    (base : Tendsto (fun j => word (w j) 0) atTop (𝓝 a))
    (lin : Tendsto (fun j => atScale (w j) (n j)) atTop (𝓝 T))
    (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K, dist (normal g (w j) (n j) x) ((D.comp T) x) ≤ ε := by
  obtain ⟨δ,dp,localD⟩ := Metric.eventually_nhds_iff.mp
    (d.isLittleO.bound (show 0 < ε/18 by positivity))
  filter_upwards [Metric.tendsto_nhds.mp base (δ/2) (by positivity),
    (zoom_limit.comp deep).eventually (gt_mem_nhds (show 0 < δ/18 by positivity)),
    Metric.tendsto_nhds.mp lin (ε/(6*(‖D‖+1))) (by positivity)] with j hj small close
  intro x hx
  apply tangent_estimate k (stop j) hx ep _ close
  apply localD (y := (word (w j) x,word (w j) 0))
  rw [Prod.dist_eq,max_lt_iff]
  change zoom (n j) < δ/18 at small
  refine ⟨?_,by linarith only [hj,dp]⟩
  linarith only [width_bound k (stop j) hx,small,hj,
    dist_triangle (word (w j) x) (word (w j) 0) a]

/-- Every sequence of marked observations admits a nonzero linear limit. -/
theorem tangent (k : Attractor K) (dg : SmoothAtK K g) (mg : Marked K g)
    (stop : ∀ j, Stop (n j) (w j)) (deep : Tendsto n atTop atTop) :
    ∃ (L : Point →L[ℝ] ℝ) (φ : ℕ → ℕ), L ≠ 0 ∧ StrictMono φ ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ K, dist (normal g (w (φ j)) (n (φ j)) x) (L x) ≤ ε := by
  obtain ⟨a,ha,α,ia,ba⟩ := k.compact.tendsto_subseq (x := fun j => word (w j) 0)
    (fun j => k.in_word (w j) k.start)
  obtain ⟨D,d⟩ := dg a ha
  obtain ⟨T,_,β,ib,bt⟩ := (isCompact_closedBall (0 : Point →L[ℝ] Point) 3).tendsto_subseq
    (x := fun j => atScale (w (α j)) (n (α j))) (fun j => lin_bound (stop (α j)))
  let φ := α ∘ β
  have i : StrictMono φ := ia.comp ib
  have u := tangent_limit (w := w ∘ φ) (n := n ∘ φ) k d (fun j => stop (φ j))
    (deep.comp i.tendsto_atTop) (ba.comp ib.tendsto_atTop) bt
  refine ⟨D.comp T,φ,?_,i,u⟩
  intro z
  obtain ⟨s,e,hs,he,h⟩ := mg
  obtain ⟨j,small⟩ := (u (e/4) (by positivity)).exists
  have upper := small _ k.finish
  rw [z,ContinuousLinearMap.zero_apply,dist_zero_right,Real.norm_eq_abs] at upper
  let y := normal g (w (φ j)) (n (φ j)) endPoint
  have lower : e/2 ≤ s*y := lower_chord k h he (stop (φ j))
  have b : s*y ≤ |y| := by simpa [abs_mul,hs] using le_abs_self (s*y)
  change |y| ≤ e/4 at upper
  linarith only [lower,b,upper,he]

end Critical.Cantor.Fibre
end
