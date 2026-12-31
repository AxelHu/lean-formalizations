import QuadScales

/-! Passing to ordinary distance with uniform constants even at distance zero. -/

noncomputable section
namespace Critical.Cantor.Quad
open Metric

variable {K : Set Point} {r y δ : ℝ}

theorem width_of_diam (k : Attractor K) {g : Point → ℝ} (c : Continuous g)
    (h : r ≤ diam (g '' K)) : Width K g r := by
  obtain ⟨x,hx,lo⟩ := k.compact.exists_isMinOn k.ne c.continuousOn
  obtain ⟨z,hz,hi⟩ := k.compact.exists_isMaxOn k.ne c.continuousOn
  refine ⟨z,hz,x,hx,h.trans (diam_le_of_forall_dist_le (abs_nonneg _) ?_)⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [Real.dist_eq,abs_le]
  have p : g x ≤ g a := lo ha
  have q : g x ≤ g b := lo hb
  have s : g a ≤ g z := hi ha
  have t : g b ≤ g z := hi hb
  constructor <;> linarith [le_abs_self (g z-g x)]

theorem recover (x z : Point) : distance z x ^ 2 = square z x :=
  Real.sq_sqrt (by unfold square; positivity)

def paid (y r : ℝ) := r * (y+r) / 8

theorem square_gap {t : ℝ} (ty : 0 ≤ t) (yy : 0 ≤ y) (rp : 0 < r)
    (h : r/2 ≤ |t-y|) : paid y r < |t^2-y^2| := by
  have big : (y+r)/4 < t+y := by
    rcases le_total y t with v | v
    · rw [abs_of_nonneg (sub_nonneg.mpr v)] at h
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr v)] at h
      linarith
  rw [show t^2-y^2 = (t-y)*(t+y) by ring,abs_mul,abs_of_nonneg (add_nonneg ty yy)]
  unfold paid
  have b := mul_lt_mul_of_pos_left big (show 0 < r/2 by positivity)
  have q := mul_le_mul_of_nonneg_right h (add_nonneg ty yy)
  linarith only [b,q]

theorem squared_width (z : Point) (hy : y ∈ distance z '' K)
    (rp : 0 < r) (big : Width K (distance z) r) :
    Width K (square z) (paid y r) := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨a,ha,b,hb,h⟩ := big
  obtain ⟨u,hu,far⟩ : ∃ u ∈ K, r/2 ≤ |distance z u - distance z x| := by
    by_cases v : r/2 ≤ |distance z a-distance z x|
    · exact ⟨a,ha,v⟩
    refine ⟨b,hb,?_⟩
    have m := h.trans (abs_sub_le _ (distance z x) _)
    rw [abs_sub_comm (distance z x)] at m
    linarith
  refine ⟨u,hu,x,hx,?_⟩
  have q := square_gap (t := distance z u) (y := distance z x)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) rp far
  rw [recover,recover] at q
  exact q.le

theorem return_radius {t : ℝ} (ty : 0 ≤ t) (yy : 0 ≤ y) (rp : 0 < r)
    (h : |t^2-y^2| ≤ paid y r) : |t-y| ≤ r := by
  by_contra! b
  exact (not_lt.mpr h) (square_gap ty yy rp (by linarith))

theorem from_square (z : Point) (yy : 0 ≤ y) (rp : 0 < r) {a b : ℝ}
    (lt : a < b) (len : δ*paid y r ≤ b-a)
    (inc : Set.Icc a b ⊆ (square z '' K) ∩ Set.Icc (y^2-paid y r) (y^2+paid y r)) :
    ∃ u v, u < v ∧ (δ/16)*r ≤ v-u ∧
      Set.Icc u v ⊆ (distance z '' K) ∩ Set.Icc (y-r) (y+r) := by
  have a₀ : 0 ≤ a := by
    obtain ⟨x,_,e⟩ := (inc (Set.left_mem_Icc.mpr lt.le)).1
    rw [← e,← recover]
    positivity
  have b₀ := a₀.trans lt.le
  have w : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt a₀ lt
  have sub : Set.Icc (Real.sqrt a) (Real.sqrt b) ⊆
      (distance z '' K) ∩ Set.Icc (y-r) (y+r) := by
    rintro t ⟨lo,hi⟩
    have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans lo
    have u : t^2 ∈ Set.Icc a b := by
      constructor
      · exact (Real.sq_sqrt a₀).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) lo 2)
      · exact (pow_le_pow_left₀ ht hi 2).trans_eq (Real.sq_sqrt b₀)
    obtain ⟨⟨x,hx,e⟩,l,m⟩ := inc u
    refine ⟨⟨x,hx,by rw [distance,e,Real.sqrt_sq ht]⟩,?_⟩
    have v := return_radius ht yy rp (by rw [abs_le]; constructor <;> linarith only [l,m])
    constructor <;> linarith [abs_le.mp v]
  refine ⟨_,_,w,?_,sub⟩
  have upper := (sub (Set.right_mem_Icc.mpr w.le)).2.2
  have q := mul_le_mul_of_nonneg_right (show Real.sqrt b + Real.sqrt a ≤ 2*(y+r)
    by linarith) (sub_nonneg.mpr w.le)
  unfold paid at len
  apply le_of_mul_le_mul_right _ (show 0 < y+r by positivity)
  linarith only [len,q,Real.sq_sqrt a₀,Real.sq_sqrt b₀]

def Intervals (Y : Set ℝ) (c : ℝ) :=
  ∀ y ∈ Y, ∀ r : ℝ, 0 < r → r ≤ diam Y →
    ∃ u v, u < v ∧ c*r ≤ v-u ∧ Set.Icc u v ⊆ Y ∩ Set.Icc (y-r) (y+r)

theorem continuous_eval (p : Coeff) : Continuous (eval p) := by
  unfold eval
  fun_prop

theorem Rep.continuous {g : Point → ℝ} (a : Rep g) : Continuous g := by
  obtain ⟨p,t,rfl⟩ := a
  exact (continuous_eval p).add continuous_const

theorem all_scales (k : Attractor K) :
    ∃ c : ℝ, 0 < c ∧
      (∀ g : Point → ℝ, Rep g → Intervals (g '' K) c) ∧
      ∀ z : Point, Intervals (distance z '' K) c := by
  obtain ⟨δ,dp,h⟩ := all_quadratics k
  refine ⟨δ/16,by positivity,?_,?_⟩
  · intro g a y hy r rp small
    obtain ⟨u,v,lt,len,inc⟩ := h g a r rp (width_of_diam k a.continuous small) y hy
    exact ⟨u,v,lt,(mul_le_mul_of_nonneg_right (by linarith : δ/16 ≤ δ) rp.le).trans len,inc⟩
  · intro z y hy r rp small
    have yy : 0 ≤ y := by
      obtain ⟨x,_,rfl⟩ := hy
      exact Real.sqrt_nonneg _
    have mem : y^2 ∈ square z '' K := by
      obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨x,hx,(recover x z).symm⟩
    have b := squared_width z hy rp (width_of_diam k (distance_continuous z) small)
    obtain ⟨a,b,lt,len,sub⟩ := h _ (squared z) _ (by unfold paid; positivity) b _ mem
    exact from_square z yy rp lt len sub

theorem example_all_scales :
    ∃ K : Set Point, Attractor K ∧ (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      ∃ c : ℝ, 0 < c ∧ (∀ g : Point → ℝ, Rep g → Intervals (g '' K) c) ∧
        ∀ z : Point, Intervals (distance z '' K) c :=
  ⟨dust,attractor,unique,attractor.separation,all_scales attractor⟩

end Critical.Cantor.Quad
