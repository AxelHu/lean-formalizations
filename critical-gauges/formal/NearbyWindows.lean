import NearbyFamily

/-! Local intervals at every point and scale. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {g : Point → ℝ} {N : ℕ} {δ r : ℝ}

theorem width_of_diam (k : Small z) (c : Continuous g)
    (h : r ≤ diam (g '' k.limitSet)) : Width k.limitSet g r := by
  obtain ⟨x,hx,lo⟩ := k.compact.exists_isMinOn ⟨_,k.start⟩ c.continuousOn
  obtain ⟨z,hz,hi⟩ := k.compact.exists_isMaxOn ⟨_,k.start⟩ c.continuousOn
  refine ⟨z,hz,x,hx,h.trans (diam_le_of_forall_dist_le (abs_nonneg _) ?_)⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [Real.dist_eq,abs_le]
  have p : g x ≤ g a := lo ha
  have q : g x ≤ g b := lo hb
  have s : g a ≤ g z := hi ha
  have t : g b ≤ g z := hi hb
  constructor <;> linarith [le_abs_self (g z-g x)]

def Close (z : Params) (K : Set Point) (g : Point → ℝ) (y r : ℝ) (w : Path) :=
  ∀ t ∈ K, |g (act z w t)-y| ≤ r

theorem coding (k : Small z) (n : ℕ) (x : Point) (hx : x ∈ k.limitSet) :
    ∃ w : Path, w.length = n ∧ ∃ u ∈ k.limitSet, act z w u = x := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,x,hx,rfl⟩
  | succ n ih =>
    obtain ⟨w,l,u,hu,e⟩ := ih x hx
    rw [k.equation] at hu
    rcases hu with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · exact ⟨w++[false],by simp [l],y,hy,by rwa [act_app]⟩
    exact ⟨w++[true],by simp [l],y,hy,by rwa [act_app]⟩

theorem small_child (k : Small z) (test : Family z k.limitSet g N δ)
    (p : 0 < r) (y : ℝ) (w : Path) (i : Bool)
    (big : Width k.limitSet (g ∘ act z w) r)
    (near : ∀ t ∈ act z [i] '' k.limitSet, |g (act z w t)-y| ≤ r) :
    Thick (g '' k.limitSet) y r δ := by
  obtain ⟨v,_,_,b⟩ := test w i r p big
  refine ⟨g (act z w (act z v 0)),?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := b 0 k.start t ht
  have mem : u ∈ k.limitSet := by
    obtain ⟨v,hv,rfl⟩ := hu
    exact k.step i hv
  exact ⟨⟨_,k.maps w mem,rfl⟩,near u hu⟩

theorem to_window (k : Small z) (test : Family z k.limitSet g N δ)
    (p : 0 < r) (big : Width k.limitSet g r) (x : Point)
    (w : Path) (hx : x ∈ act z w '' k.limitSet) (near : Close z k.limitSet g (g x) r w) :
    Thick (g '' k.limitSet) (g x) r δ := by
  induction w using List.reverseRecOn with
  | nil =>
    apply small_child k test p _ [] false big
    rintro _ ⟨u,hu,rfl⟩
    exact near _ (k.step false hu)
  | append_singleton w i ih =>
    obtain ⟨u,hu,e⟩ := hx
    rw [compose] at e
    change act z w (act z [i] u) = x at e
    have inside := k.step i hu
    by_cases h : Close z k.limitSet g (g x) r w
    · exact ih ⟨_,inside,e⟩ h
    · apply small_child k test p _ w i
      · unfold Close at h
        push Not at h
        obtain ⟨t,ht,far⟩ := h
        refine ⟨t,ht,act z [i] u,inside,?_⟩
        simp only [Function.comp_apply,e]
        exact far.le
      · rintro _ ⟨u,hu,rfl⟩
        have b := near u hu
        rw [compose] at b
        exact b

theorem intervals (k : Small z) (test : Family z k.limitSet g N δ)
    (L : ℝ) (pl : 0 < L) (lip : ∀ x ∈ k.limitSet, ∀ y ∈ k.limitSet, dist (g x) (g y) ≤ L * dist x y)
    (smooth : Continuous g) (pd : 0 < δ) : Intervals (g '' k.limitSet) (2*δ) := by
  rintro _ ⟨x,hx,rfl⟩ r p small
  have big := width_of_diam k smooth small
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos p (show 0 < L*6 by positivity)) (show (61:ℝ)/100 < 1 by norm_num)
  obtain ⟨w,len,u,hu,e⟩ := coding k n x hx
  apply window pd p
  refine to_window k test p big x w ⟨u,hu,e⟩ ?_
  intro y hy
  rw [← e,← Real.dist_eq]
  have d : dist y u ≤ 6 := by
    linarith [mem_closedBall.mp (k.sub hy).1.1,mem_closedBall.mp (k.sub hu).1.1,dist_triangle y 0 u,dist_comm (0:Point) u]
  have u := k.dist_word w y u
  rw [len] at u
  have b := u.trans (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ ((61:ℝ)/100)^n))
  have t := (lt_div_iff₀ (show 0 < L*6 by positivity)).mp hn
  exact (lip _ (k.maps w hy) _ (k.maps w hu)).trans
    ((mul_le_mul_of_nonneg_left b pl.le).trans (by linarith only [t]))

end Critical.Cantor.Near
end
