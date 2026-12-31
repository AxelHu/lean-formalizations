import QuadBuffer

/-! From a child containing a definite interval to a definite interval
in every neighbourhood of every point of a quadratic image. -/

noncomputable section
namespace Critical.Cantor.Quad

def Thick (Y : Set ℝ) (y r δ : ℝ) :=
  ∃ m : ℝ, ∀ t : ℝ, |t-m| ≤ δ*r → t ∈ Y ∧ |t-y| ≤ r

def Width (K : Set Point) (g : Point → ℝ) (r : ℝ) :=
  ∃ x ∈ K, ∃ y ∈ K, r ≤ |g x-g y|

def Close (K : Set Point) (g : Point → ℝ) (y r : ℝ) (w : List Bool) :=
  ∀ t ∈ K, |g (word w t)-y| ≤ r

variable {K : Set Point} {g : Point → ℝ} {N : ℕ} {δ r : ℝ}

theorem at_child (k : Attractor K) (test : Uniform K N δ)
    (a : Rep g) (p : 0 < r) (y : ℝ) (w : List Bool) (i : Bool)
    (big : Width K (g ∘ word w) r)
    (near : ∀ t ∈ branch i '' K, |g (word w t)-y| ≤ r) :
    Thick (g '' K) y r δ := by
  obtain ⟨v,_,_,b⟩ := test (a.precompose w) i r p big
  refine ⟨g (word w (word v 0)),?_⟩
  intro t ht
  obtain ⟨z,hz,rfl⟩ := b 0 k.start t ht
  have mem : z ∈ K := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact (short_branch k i).1 hu
  exact ⟨⟨_,k.in_word w mem,rfl⟩,near z hz⟩

theorem descend (k : Attractor K) (test : Uniform K N δ)
    (a : Rep g) (p : 0 < r) (big : Width K g r) (x : Point)
    (w : List Bool) (hx : x ∈ word w '' K) (near : Close K g (g x) r w) :
    Thick (g '' K) (g x) r δ := by
  induction w using List.reverseRecOn with
  | nil =>
    apply at_child k test a p _ [] false big
    rintro _ ⟨u,hu,rfl⟩
    exact near _ (k.in_left hu)
  | append_singleton w i ih =>
    obtain ⟨z,hz,e⟩ := hx
    rw [append] at e
    change word w (branch i z) = x at e
    have inside := (short_branch k i).1 hz
    by_cases h : Close K g (g x) r w
    · exact ih ⟨_,inside,e⟩ h
    · apply at_child k test a p _ w i
      · unfold Close at h
        push Not at h
        obtain ⟨t,ht,far⟩ := h
        refine ⟨t,ht,branch i z,inside,?_⟩
        simp only [Function.comp_apply,e]
        exact far.le
      · rintro _ ⟨u,hu,rfl⟩
        have b := near u hu
        rw [append] at b
        exact b

theorem at_scale (k : Attractor K) (test : Uniform K N δ)
    (a : Rep g) (p : 0 < r) (big : Width K g r) (x : Point) (hx : x ∈ K) :
    Thick (g '' K) (g x) r δ := by
  obtain ⟨q,t,h⟩ := a
  have l : 0 < 39*‖q‖+1 := by positivity
  obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one
    (div_pos p (show 0 < (39*‖q‖+1)*6 by positivity))
    (show (61:ℝ)/100 < 1 by norm_num)
  obtain ⟨w,len,z,hz,e⟩ := k.coding n x hx
  refine descend k test ⟨q,t,h⟩ p big x w ⟨z,hz,e⟩ ?_
  intro y hy
  rw [← e,h,add_sub_add_right_eq_sub]
  have d : dist y z ≤ 6 := by
    linarith [k.bounded y hy,k.bounded z hz,dist_triangle y 0 z,dist_comm (0:Point) z]
  have u := word_dist w y z
  rw [len] at u
  refine (variation k q _ (k.in_word w hy) _ (k.in_word w hz)).trans ?_
  have b := u.trans (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ ((61:ℝ)/100)^n))
  have t₀ := (lt_div_iff₀ (show 0 < (39*‖q‖+1)*6 by positivity)).mp small
  exact (mul_le_mul (show 39*‖q‖ ≤ 39*‖q‖+1 by linarith)
    b dist_nonneg l.le).trans (by linarith only [t₀])

theorem window {Y : Set ℝ} {y : ℝ} (d : 0 < δ) (p : 0 < r) (b : Thick Y y r δ) :
    ∃ u v, u < v ∧ 2*δ*r ≤ v-u ∧ Set.Icc u v ⊆ Y ∩ Set.Icc (y-r) (y+r) := by
  obtain ⟨m,h⟩ := b
  refine ⟨m-δ*r,m+δ*r,by linarith [mul_pos d p],le_of_eq (by ring),?_⟩
  rintro t ⟨a,c⟩
  obtain ⟨e,f⟩ := h t (by rw [abs_le]; constructor <;> linarith)
  exact ⟨e,by constructor <;> linarith [abs_le.mp f]⟩

theorem all_quadratics (k : Attractor K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Point → ℝ, Rep g → ∀ r : ℝ, 0 < r →
      Width K g r → ∀ y ∈ g '' K,
        ∃ u v, u < v ∧ δ*r ≤ v-u ∧
          Set.Icc u v ⊆ (g '' K) ∩ Set.Icc (y-r) (y+r) := by
  obtain ⟨N,d,pos,_,h⟩ := uniform_buffer k
  refine ⟨2*d,by positivity,?_⟩
  rintro g a r p big _ ⟨x,hx,rfl⟩
  exact window pos p (at_scale k h a p big x hx)

end Critical.Cantor.Quad
