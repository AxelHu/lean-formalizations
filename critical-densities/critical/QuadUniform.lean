import QuadVariation

/-! Compactness modulo additive constants and positive dilations gives
one bound for the length of the word and one lower slope for all
normalized polynomials on either of the first two cylinders. -/

noncomputable section
namespace Critical.Cantor.Quad
open Filter Topology
variable {K : Set Point}

theorem stable (k : Attractor K) {T : Point → Point} (u : Short K T)
    {s e : ℝ} (hs : |s| = 1) {p q : Coeff}
    (h : Rises K (fun x => s * eval p (T x)) e) (b : dist q p < e/800) :
    Rises K (fun x => s * eval q (T x)) (e/2) := by
  intro x hx y hy f
  have err := variation k (q-p) (T y) (u.1 hy) (T x) (u.1 hx)
  have d := (u.2 y x).trans ((dist_comm y x).le.trans (cone_dist f))
  have z := err.trans (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 39 * ‖q-p‖))
  rw [eval_sub,eval_sub] at z
  have a : |s*((eval q (T y)-eval p (T y))-(eval q (T x)-eval p (T x)))| ≤
      39 * ‖q-p‖ * (10*(y 0-x 0)) := by rw [abs_mul,hs,one_mul]; exact z
  rw [dist_eq_norm] at b
  have t := sub_pos.mpr f.1
  linarith only [(abs_le.mp a).1,h x hx y hy f,
    mul_lt_mul_of_pos_right b t,mul_nonneg (norm_nonneg (q-p)) t.le]

def Found (K : Set Point) (i : Bool) (p : Coeff) (N : ℕ) (e : ℝ) :=
  ∃ (w : List Bool) (s : ℝ), w.length ≤ N ∧ Set.MapsTo (word w) K (branch i '' K) ∧
    |s| = 1 ∧ Rises K (fun x => s * eval p (word w x)) e

theorem on_sphere (k : Attractor K) (i : Bool) :
    ∃ (N : ℕ) (e : ℝ), 0 < e ∧ ∀ p : Coeff, ‖p‖ = 1 → Found K i p N e := by
  by_contra! bad
  have fail (n : ℕ) : ∃ p : Coeff, ‖p‖ = 1 ∧ ¬Found K i p n (1/(n+1:ℝ)) :=
    bad n _ (by positivity)
  choose p unit miss using fail
  have mem (n) : p n ∈ Metric.sphere (0:Coeff) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,unit]
  obtain ⟨q,hq,a,mono,lim⟩ := (isCompact_sphere (0:Coeff) 1).tendsto_subseq mem
  have nq : q ≠ 0 := by
    rw [Metric.mem_sphere,dist_zero_right] at hq
    exact norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  obtain ⟨T,s,e,b,u,⟨w,rfl⟩,hs,he,g⟩ := good k nq i
  have near := Metric.tendsto_nhds.mp lim (e/800) (by positivity)
  have late := mono.tendsto_atTop.eventually (eventually_ge_atTop w.length)
  have small := mono.tendsto_atTop.eventually
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show 0 < e/2 by positivity)))
  obtain ⟨n,t,sz,l⟩ := (near.and (small.and late)).exists
  refine miss (a n) ⟨w,s,l,u,hs,?_⟩
  intro x hx y hy f
  exact (mul_le_mul_of_nonneg_right sz.le (sub_nonneg.mpr f.1.le)).trans
    (stable k b hs g t x hx y hy f)

theorem all_coeff (k : Attractor K) (i : Bool) :
    ∃ (N : ℕ) (e : ℝ), 0 < e ∧ ∀ p : Coeff, p ≠ 0 → Found K i p N (e*‖p‖) := by
  obtain ⟨N,e,he,b⟩ := on_sphere k i
  refine ⟨N,e,he,?_⟩
  intro p hp
  have t := norm_pos_iff.mpr hp
  have u : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg t.le,inv_mul_cancel₀ t.ne']
  obtain ⟨w,s,len,incl,hs,h⟩ := b _ u
  refine ⟨w,s,len,incl,hs,?_⟩
  intro x hx y hy f
  have r := h x hx y hy f
  simp only [eval_smul] at r
  have m := mul_le_mul_of_nonneg_left r t.le
  rw [show ‖p‖ * (s * (‖p‖⁻¹ * eval p (word w y)) -
        s * (‖p‖⁻¹ * eval p (word w x))) =
      s * eval p (word w y) - s * eval p (word w x) by field_simp] at m
  exact (show e*‖p‖*(y 0-x 0) = ‖p‖*(e*(y 0-x 0)) by ring).le.trans m

theorem word_short (k : Attractor K) (w : List Bool) : Short K (word w) :=
  ⟨k.in_word w,fun x y => (word_dist w x y).trans
    (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (by norm_num) (by norm_num)))⟩

theorem read (k : Attractor K) (p : Coeff) (w : List Bool)
    {s e : ℝ} (hs : |s| = 1) (he : 0 < e)
    (h : Rises K (fun x => s * eval p (word w x)) e) :
    Reading K (fun x => s * eval p (word w x)) (39*‖p‖+1) := by
  refine ⟨by positivity,?_,?_⟩
  · intro x hx y hy
    have d := word_short k w
    rw [Real.dist_eq,← mul_sub,abs_mul,hs,one_mul]
    refine (variation k p _ (d.1 hx) _ (d.1 hy)).trans ?_
    exact mul_le_mul (by linarith) (d.2 x y) dist_nonneg (by positivity)
  · intro x hx y hy f
    exact sub_pos.mp ((mul_pos he (sub_pos.mpr f.1)).trans_le (h x hx y hy f))

end Critical.Cantor.Quad
