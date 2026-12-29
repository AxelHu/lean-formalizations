import JetAccess

/-! Transfer the existing all-scale interval argument from quadratics
to an arbitrary smooth reading with the verified child buffers.
The descent is adapted from QuadScales. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree

variable {K : Set Point} {g : Point → ℝ} {N : ℕ} {δ r : ℝ}

theorem small_child (k : Attractor K) (test : Family K g N δ)
    (p : 0 < r) (y : ℝ) (w : Path) (i : Bool)
    (big : Width K (g ∘ word w) r)
    (near : ∀ t ∈ branch i '' K, |g (word w t)-y| ≤ r) :
    Thick (g '' K) y r δ := by
  obtain ⟨v,_,_,b⟩ := test w i r p big
  refine ⟨g (word w (word v 0)),?_⟩
  intro t ht
  obtain ⟨z,hz,rfl⟩ := b 0 k.start t ht
  have mem : z ∈ K := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact (short_branch k i).1 hu
  exact ⟨⟨_,k.in_word w mem,rfl⟩,near z hz⟩

theorem to_window (k : Attractor K) (test : Family K g N δ)
    (p : 0 < r) (big : Width K g r) (x : Point)
    (w : Path) (hx : x ∈ word w '' K) (near : Close K g (g x) r w) :
    Thick (g '' K) (g x) r δ := by
  induction w using List.reverseRecOn with
  | nil =>
    apply small_child k test p _ [] false big
    rintro _ ⟨u,hu,rfl⟩
    exact near _ (k.in_left hu)
  | append_singleton w i ih =>
    obtain ⟨z,hz,e⟩ := hx
    rw [Quad.append] at e
    change word w (branch i z) = x at e
    have inside := (short_branch k i).1 hz
    by_cases h : Close K g (g x) r w
    · exact ih ⟨_,inside,e⟩ h
    · apply small_child k test p _ w i
      · unfold Close at h
        push Not at h
        obtain ⟨t,ht,far⟩ := h
        refine ⟨t,ht,branch i z,inside,?_⟩
        simp only [Function.comp_apply,e]
        exact far.le
      · rintro _ ⟨u,hu,rfl⟩
        have b := near u hu
        rw [Quad.append] at b
        exact b

theorem intervals (k : Attractor K) (test : Family K g N δ)
    (smooth : ContDiff ℝ ∞ g) (pd : 0 < δ) : Intervals (g '' K) (2*δ) := by
  rintro _ ⟨x,hx,rfl⟩ r p small
  have big := width_of_diam k smooth.continuous small
  obtain ⟨L,pl,lip⟩ := smooth_lip k smooth
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos p (show 0 < L*6 by positivity)) (show (61:ℝ)/100 < 1 by norm_num)
  obtain ⟨w,len,z,hz,e⟩ := k.coding n x hx
  apply window pd p
  refine to_window k test p big x w ⟨z,hz,e⟩ ?_
  intro y hy
  rw [← e,← Real.dist_eq]
  have d : dist y z ≤ 6 := by
    linarith [k.bounded y hy,k.bounded z hz,dist_triangle y 0 z,dist_comm (0:Point) z]
  have u := word_dist w y z
  rw [len] at u
  have b := u.trans (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ ((61:ℝ)/100)^n))
  have t := (lt_div_iff₀ (show 0 < L*6 by positivity)).mp hn
  exact (lip _ (k.in_word w hy) _ (k.in_word w hz)).trans
    ((mul_le_mul_of_nonneg_left b pl.le).trans (by linarith only [t]))

end Critical.Cantor.Jets
end
