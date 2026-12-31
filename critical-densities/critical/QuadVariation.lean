import QuadSpace

/-! A common Lipschitz bound and a lower bound in the increment cone. -/

noncomputable section
namespace Critical.Cantor.Quad

variable {K : Set Point}

theorem coord_bound (k : Attractor K) (x : Point) (hx : x ∈ K) (i : Fin 3) :
    |x i| ≤ 3 := by
  have h := abs_le.mpr (coord x 0 i)
  simp only [Pi.zero_apply,sub_zero] at h
  exact h.trans (k.bounded x hx)

theorem monomial (k : Attractor K) (x y : Point) (hx : x ∈ K) (hy : y ∈ K)
    (i j : Fin 3) : |x i*x j-y i*y j| ≤ 6 * dist x y := by
  rw [show x i*x j-y i*y j = x i*(x j-y j)+(x i-y i)*y j by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have a := mul_le_mul (coord_bound k x hx i) (abs_le.mpr (coord x y j))
    (abs_nonneg _) (by norm_num)
  have b := mul_le_mul (abs_le.mpr (coord x y i)) (coord_bound k y hy j)
    (abs_nonneg _) dist_nonneg
  linarith

theorem coeff_bound (p : Coeff) (i : Fin 9) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i

theorem variation (k : Attractor K) (p : Coeff)
    (x : Point) (hx : x ∈ K) (y : Point) (hy : y ∈ K) :
    |eval p x - eval p y| ≤ 39 * ‖p‖ * dist x y := by
  have a (i j) := abs_le.mp ((abs_mul (p i) (x j-y j)).le.trans
    (mul_le_mul (coeff_bound p i) (abs_le.mpr (coord x y j))
      (abs_nonneg _) (norm_nonneg _)))
  have b (i j l) := abs_le.mp ((abs_mul (p i) (x j*x l-y j*y l)).le.trans
    (mul_le_mul (coeff_bound p i) (monomial k x y hx hy j l)
      (abs_nonneg _) (norm_nonneg _)))
  unfold eval
  rw [abs_le]
  constructor <;> linarith only [a 0 0,a 1 1,a 2 2,
      b 3 0 0,b 4 1 1,b 5 2 2,b 6 0 1,b 7 0 2,b 8 1 2]

theorem oscillation (k : Attractor K) (p : Coeff)
    (x : Point) (hx : x ∈ K) (y : Point) (hy : y ∈ K) :
    |eval p x - eval p y| ≤ 234 * ‖p‖ := by
  have b : dist x y ≤ 6 := by
    linarith [k.bounded x hx,k.bounded y hy,dist_triangle x 0 y,dist_comm (0:Point) y]
  exact (variation k p x hx y hy).trans
    ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 39*‖p‖)).trans_eq (by ring))

theorem cone_dist {x y : Point} (h : Forward x y) :
    dist x y ≤ 10*(y 0-x 0) := by
  rw [dist_comm,dist_pi_le_iff']
  intro i
  fin_cases i <;> rw [Real.dist_eq]
  · change |y 0 - x 0| ≤ _
    rw [abs_of_pos (sub_pos.mpr h.1)]
    linarith [h.1]
  · exact h.2.1
  · exact h.2.2

def Rises (K : Set Point) (f : Point → ℝ) (e : ℝ) :=
  ∀ x ∈ K, ∀ y ∈ K, Forward x y → e*(y 0-x 0) ≤ f y - f x

theorem positive {f : Point → ℝ} {a d : ℝ} (h : Leading K f a d) (p : 0 < d) :
    ∃ n : ℕ, ∃ e : ℝ, 0 < e ∧ Rises K (f ∘ shrink n) e := by
  suffices ∃ n, Rises K (f ∘ shrink n) ((d/2)*(3/5)^n) by
    obtain ⟨n,u⟩ := this
    exact ⟨n,_,by positivity,u⟩
  unfold Rises
  by_contra! bad
  choose x hx y hy s b using bad
  obtain ⟨n,u⟩ := ((h.slope x y hx hy s).eventually_const_lt
    (show d/2 < d by linarith)).exists
  have m := (lt_div_iff₀ (scale_pos _ (s n))).mp u
  rw [scale,← mul_assoc] at m
  exact (not_lt.mpr m.le) (b n)

def Short (K : Set Point) (T : Point → Point) :=
  Set.MapsTo T K K ∧ ∀ x y, dist (T x) (T y) ≤ dist x y

theorem Short.comp {F G : Point → Point} (f : Short K F) (g : Short K G) :
    Short K (F ∘ G) :=
  ⟨f.1.comp g.1,fun x y => (f.2 (G x) (G y)).trans (g.2 x y)⟩

theorem short_branch (k : Attractor K) (i : Bool) : Short K (branch i) := by
  refine ⟨k.in_word [i],fun x y => (branch_dist i x y).trans ?_⟩
  exact mul_le_of_le_one_left dist_nonneg (by norm_num)

theorem short_shrink (k : Attractor K) (n : ℕ) : Short K (shrink n) :=
  ⟨k.shrinks n,shrink_dist n⟩

theorem append (a b : List Bool) : word (a ++ b) = word a ∘ word b := by
  induction a with
  | nil => rfl
  | cons i w ih =>
    simp only [List.cons_append,word,ih]
    rfl

theorem zeros (n : ℕ) : word (List.replicate n false) = shrink n := by
  induction n with
  | zero => exact funext fun x => (shrink_zero x).symm
  | succ n ih =>
    rw [List.replicate_succ,word,ih]
    exact funext fun x => (shrink_succ n x).symm

theorem good (k : Attractor K) {p : Coeff} (hp : p ≠ 0) (i : Bool) :
    ∃ (T : Point → Point) (s e : ℝ), Short K T ∧ Set.MapsTo T K (branch i '' K) ∧
      (∃ w, T = word w) ∧ |s| = 1 ∧ 0 < e ∧ Rises K (fun x => s * eval p (T x)) e := by
  obtain ⟨q,t,hq,eq⟩ := child hp i
  obtain ⟨n,d⟩ := detects hq
  obtain ⟨a,h⟩ := eval_test k q n
  obtain ⟨s,hs,b⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < s*derivative q n := by
    rcases lt_or_gt_of_ne d with u | u
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,by norm_num,by linarith⟩
  obtain ⟨m,e,he,up⟩ := positive (h.multiple s) b
  let T := shrink n ∘ right ∘ shrink m
  have short : Short K T :=
    (short_shrink k n).comp ((short_branch k true).comp (short_shrink k m))
  refine ⟨branch i ∘ T,s,e,(short_branch k i).comp short,
    fun x hx => ⟨T x,short.1 hx,rfl⟩,?_,hs,he,?_⟩
  · refine ⟨i :: (List.replicate n false ++ true :: List.replicate m false),?_⟩
    rw [word,append,word,zeros,zeros]
    rfl
  intro x hx y hy u
  change _ ≤ s*eval p (branch i (T y)) - s*eval p (branch i (T x))
  rw [eq,eq]
  have a₁ : e*(y 0-x 0) ≤ s*eval q (T y) - s*eval q (T x) := up _ hx _ hy u
  linarith only [a₁]

end Critical.Cantor.Quad
