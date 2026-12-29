import IteratedGains
import FirstHits
import FiniteGeometry

/-! ### Interpolation -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {p : Law I} {A : I → E →L[ℝ] E}

def blend (t a b : ℝ) := (1-t)*a+t*b

/-- The logarithm of the fractional exterior cost divided by word weight. -/
def fraction (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) (w : List I) :=
  blend t (logOp (weighted p A r) w) (logOp (weighted p A (r+1)) w)

def fractionalRate (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) :=
  blend t (exponent p (fun i => pull r (A i))) (exponent p (fun i => pull (r+1) (A i)))
    + p.entropy

def exteriorCost (r : ℕ) (t : ℝ) (D : E →L[ℝ] E) :=
  Real.exp (blend t (Real.log ‖pull r D‖) (Real.log ‖pull (r+1) D‖))

def FractionalSavings (p : Law I) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) :=
  fractionalRate p A r t < 0 ∨ (fractionalRate p A r t = 0 ∧
    ∃ w, exteriorCost r t (cylinder A w) < p.weight w)

variable {t : ℝ} (p : Law I) (onto : ∀ i, Function.Surjective (A i))

include onto in
theorem log_cylinder [Nontrivial (Form E r)] (w : List I) :
    Real.log ‖pull r (cylinder A w)‖ = Real.log (p.weight w) + logOp (weighted p A r) w := by
  rw [cylinder_norm p,Real.log_mul (p.weight_pos w).ne'
    (norm_ne_zero_iff.mpr (inj_nonzero (prod_inj (weighted_inj p onto r) w)))]
  rfl

variable [Nontrivial (Form E r)] [Nontrivial (Form E (r+1))]

include onto in
theorem volume_ratio (t : ℝ) (w : List I) :
    exteriorCost r t (cylinder A w) = p.weight w * Real.exp (fraction p A r t w) := by
  rw [exteriorCost,log_cylinder p onto,log_cylinder p onto]
  unfold fraction blend
  conv_rhs => lhs;rw [← Real.exp_log (p.weight_pos w)]
  rw [← Real.exp_add]
  congr 1
  ring

include onto in
theorem fractional_control [FiniteDimensional ℝ E] (ht : t ∈ Set.Icc (0:ℝ) 1) :
    UpperRate p (fraction p A r t) (fractionalRate p A r t) := by
  letI := form_finite (E := E) r
  letI := form_finite (E := E) (r+1)
  have x := UpperRate.op p (weighted_inj p onto r)
  have y := UpperRate.op p (weighted_inj p onto (r+1))
  have u := (x.scale (sub_nonneg.mpr ht.2)).add (y.scale ht.1)
  rw [weighted_rate p onto,weighted_rate p onto] at u
  have e : fractionalRate p A r t = (1-t)*threshold p A r + t*threshold p A (r+1) := by
    unfold fractionalRate threshold blend
    ring
  rw [e]
  exact u

include onto in
theorem fractional_depth [FiniteDimensional ℝ E] (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : FractionalSavings p A r t) : Deep p (fraction p A r t) := by
  have rate := fractional_control p onto (r := r) ht
  rcases h with low|⟨eq,w,gain⟩
  · exact (rate.control low.le).deep (rate.strict low)
  rw [volume_ratio p onto] at gain
  have u : Real.exp (fraction p A r t w) < 1 := by
    exact lt_of_mul_lt_mul_left (gain.trans_eq (mul_one _).symm) (p.weight_pos _).le
  exact (rate.control eq.le).deep ⟨w,Real.exp_lt_one_iff.mp u⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### CoordinateVolume -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

variable [FiniteDimensional ℝ E]

theorem coordinate_volume {J : Type*} (b : Basis J ℝ E) (s : Fin r → J)
    (hs : Function.Injective s) :
    ∃ ω : Form E r, ω (b ∘ s) = 1 := by
  classical
  induction r with
  | zero => exact ⟨constOfIsEmptyLIE ℝ E ℝ (Fin 0) 1,rfl⟩
  | succ r ih =>
    let t : Fin r → J := s ∘ Fin.succ
    let v : Fin r → E := b ∘ t
    let x := b (s 0)
    obtain ⟨ω,hω⟩ := ih t (hs.comp (Fin.succ_injective r))
    let f := (b.coord (s 0)).toContinuousLinearMap
    let P := (1 : E →L[ℝ] E) - f.smulRight x
    have fx : f x = 1 := by
      change (b.repr (b (s 0))) (s 0) = 1
      simp
    have fv (i : Fin r) : f (v i) = 0 := by
      change (b.repr (b (s i.succ))) (s 0) = 0
      simp [hs.eq_iff]
    have px : P x = 0 := by simp [P,fx]
    have pv : P ∘ v = v := by funext i; simp [P,fv]
    have eq : b ∘ s = Fin.cons x v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      simp [v,t]
    refine ⟨liftForm f P ω,?_⟩
    rw [eq,lift_eval f ω px,pv,fx,one_mul]
    exact hω

theorem form_nontrivial (h : r ≤ finrank ℝ E) : Nontrivial (Form E r) := by
  obtain ⟨ω,hω⟩ := coordinate_volume (finBasis ℝ E) _ (Fin.castLE_injective h)
  refine ⟨ω,0,fun eq => ?_⟩
  rw [eq] at hω
  exact zero_ne_one hω

end Passage
end FlagRecovery.Barrier
end

/-! ### AdjacentNet -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {E : Type*} [NormedAddCommGroup E] {X : Set E} {r : ℕ} {M N : ℝ}

/-- One and the same finite ball cover for two adjacent exterior powers. -/
def Adjacent (r : ℕ) (X : Set E) (M N : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → E) (h : ℝ), 0 < h ∧ 0 < Fintype.card J ∧
    (∀ x ∈ X, ∃ j, ‖x-c j‖ ≤ h) ∧ (Fintype.card J:ℝ) * h^r ≤ M ∧
      (Fintype.card J:ℝ) * h^(r+1) ≤ N

theorem one_adjacent {h : ℝ} (pos : 0 < h) (near : ∀ x ∈ X, ‖x‖ ≤ h)
    (lower : h^r ≤ M) (upper : h^(r+1) ≤ N) : Adjacent r X M N := by
  refine ⟨Unit,inferInstance,fun _ => 0,h,pos,by simp,fun x hx => ⟨(),?_⟩,?_,?_⟩
  · simpa using near x hx
  · simpa using lower
  simpa using upper

theorem zero_adjacent (hr : 0 < r) (hm : 0 < M) (hn : 0 < N)
    (nil : ∀ x ∈ X, x = 0) : Adjacent r X M N := by
  let h := min (min M N) 1
  have pos : 0 < h := lt_min (lt_min hm hn) one_pos
  refine one_adjacent pos (fun x hx => by rw [nil x hx,norm_zero];exact pos.le) ?_ ?_
  · exact (pow_le_of_le_one pos.le (min_le_right _ _) hr.ne').trans
      ((min_le_left _ _).trans (min_le_left _ _))
  exact (pow_le_of_le_one pos.le (min_le_right _ _) (Nat.succ_ne_zero r)).trans
    ((min_le_left _ _).trans (min_le_right _ _))

variable {h R : ℝ} {L J : ℕ}

theorem grid_price (pos : 0 < R) (ph : 0 < h) (near : (L:ℝ)*h ≤ 3*R)
    (paid : (J:ℝ)*h^r ≤ M) :
    ((J:ℝ)*L)*(2*h)^(r+1) ≤ (3*2^(r+1))*R*M := by
  calc
    _ = 2^(r+1) * ((L:ℝ)*h) * ((J:ℝ)*h^r) := by rw [mul_pow,pow_succ h];ring
    _ ≤ 2^(r+1) * (3*R) * M := mul_le_mul
      (mul_le_mul_of_nonneg_left near (by positivity)) paid (by positivity) (by positivity)
    _ = _ := by ring

theorem large_price (pos : 0 < R) (lt : R ≤ h) (card : 0 < J)
    (paid : (J:ℝ)*h^r ≤ M) :
    R^(r+1) ≤ (3*2^(r+1))*R*M := by
  have ph := pos.trans_le lt
  have le : R^r ≤ M :=
    (pow_le_pow_left₀ pos.le lt r).trans
      ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast card)).trans paid)
  have k : (1:ℝ) ≤ 3*2^(r+1) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  rw [pow_succ',mul_assoc]
  exact (mul_le_mul_of_nonneg_left le pos.le).trans
    (le_mul_of_one_le_left (mul_nonneg pos.le ((by positivity : (0:ℝ) ≤ R^r).trans le)) k)

end Passage
end FlagRecovery.Barrier
end

/-! ### AdjacentTube -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

/-- Intervals along the removed coordinate times a transverse ball cover. -/
theorem both_tube {X : Set E} {R M N : ℝ} (hr : 0 < R)
    (rad : ∀ x ∈ X, ‖x‖ ≤ R)
    {u : E} {f : E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (hu : ‖u‖ = 1) (hf : ‖f‖ = 1) (split : ∀ x : E, x = P x + f x • u)
    (cover : Adjacent r (P '' X) M N) :
    Adjacent (r+1) X ((3 * 2^(r+1)) * R * M) ((3 * 2^(r+1+1)) * R * N) := by
  obtain ⟨J,inst,c,h,hh,card,cov,cost,bill⟩ := cover
  by_cases small : h ≤ R
  · obtain ⟨L,a,hn,price,near⟩ := grid hh small
    let centre (z : J × Fin L) := c z.1 + (a z.2) • u
    refine ⟨J × Fin L,inferInstance,centre,2*h,by positivity,?_,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_pos card hn
    · intro y hy
      obtain ⟨j,hj⟩ := cov _ (Set.mem_image_of_mem P hy)
      have lt : ‖f y‖ ≤ R := (f.le_opNorm _).trans (by rw [hf,one_mul]; exact rad y hy)
      obtain ⟨i,hi⟩ := near _ lt
      refine ⟨(j,i),?_⟩
      have eq : y - centre (j,i) = (P y - c j) + (f y - a i) • u := by
        unfold centre
        nth_rw 1 [split y]
        rw [sub_smul]
        abel
      rw [eq]
      exact le_trans (norm_add_le _ _) (by rw [norm_smul,hu,mul_one]; linarith)
    · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      exact grid_price hr hh price cost
    · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      exact grid_price hr hh price bill
  · exact one_adjacent hr rad (large_price hr (le_of_not_ge small) card cost)
      (large_price hr (le_of_not_ge small) card bill)

end Passage
end FlagRecovery.Barrier
end

/-! ### SimultaneousCover -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Module ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

theorem cap_one {X : Set E} {M : ℝ} (hm : 0 < M) (h : Cap 1 X M)
    (x : E) (hx : x ∈ X) : ‖x‖ ≤ M := by
  by_cases hz : x = 0
  · simpa [hz] using hm.le
  obtain ⟨_,_,_,_,hf,hfx,hpx,hp,_⟩ := split_vector hz
  have k := cap_zero (cap_project h hm hx hz hf hfx hp hpx)
  have p := (le_div_iff₀ (norm_pos_iff.mpr hz)).mp k
  simpa [loss] using p

theorem adjacent_cover (r : ℕ) {X : Set E} (comp : IsCompact X) (ne : X.Nonempty)
    {M N : ℝ} (hm : 0 < M) (hn : 0 < N) (a : Cap r X M) (b : Cap (r+1) X N) :
    Adjacent r X (factor r * M) (factor (r+1) * N) := by
  induction r generalizing X M N with
  | zero =>
    apply one_adjacent hn (cap_one hn b)
    · simpa [factor] using cap_zero a
    norm_num [factor,loss]
    linarith
  | succ r ih =>
    obtain ⟨x,hx,maximal⟩ := comp.exists_isMaxOn ne continuous_norm.continuousOn
    have rad (y) (hy : y ∈ X) : ‖y‖ ≤ ‖x‖ := maximal hy
    by_cases hz : x = 0
    · exact zero_adjacent (Nat.succ_pos r) (mul_pos (factor_pos _) hm)
        (mul_pos (factor_pos _) hn)
        (fun y hy => norm_le_zero_iff.mp (by simpa only [hz,norm_zero] using rad y hy))
    have hr := norm_pos_iff.mpr hz
    obtain ⟨u,f,P,hu,hf,hfx,hpx,hp,parts⟩ := split_vector hz
    have s := cap_project a hm hx hz hf hfx hp hpx
    have t := cap_project b hn hx hz hf hfx hp hpx
    have next := ih (comp.image P.continuous) (ne.image P)
      (div_pos (mul_pos hm (loss_pos _)) hr) (div_pos (mul_pos hn (loss_pos _)) hr) s t
    have cov := both_tube hr rad hu hf parts next
    convert cov using 1
    · rw [factor];field_simp
    · rw [factor];field_simp

end Passage
end FlagRecovery.Barrier
end

/-! ### CylinderRatios -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

variable [Nontrivial V]

theorem product_ceiling (inj : ∀ i, Function.Injective (T i)) :
    ∃ J ≥ 0, ∀ w : List I, logOp T w ≤ w.length * J := by
  let J := ∑ i, |height (T i)|
  refine ⟨J,by unfold J;positivity,fun w => ?_⟩
  unfold logOp
  induction w with
  | nil => simp [height,prodOp]
  | cons i w ih =>
    have e : height (T i) ≤ J := (le_abs_self _).trans
      (single_le_sum (f := fun j => |height (T j)|) (fun _ _ => abs_nonneg _) (mem_univ i))
    rw [prodOp,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (comp_log (prod_inj inj w) (inj i)).trans (by linarith)

theorem product_floor [FiniteDimensional ℝ V] (inj : ∀ i, Function.Injective (T i)) :
    ∃ J ≥ 0, ∀ w : List I, -(w.length * J) ≤ logOp T w := by
  obtain ⟨J,hJ,one⟩ := height_lower inj
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  refine ⟨J,hJ,fun w => ?_⟩
  have v (y : V) (hy : y ≠ 0) :
      height y - w.length * J ≤ height (prodOp T w y) := by
    induction w generalizing y with
    | nil => simp [prodOp]
    | cons i w ih =>
      rw [prodOp,ContinuousLinearMap.mul_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact le_trans (by linarith [one y hy i]) (ih _ (preserves inj _ hy i))
  unfold logOp
  linarith [v x hx,vector_upper (prod_inj inj w) hx]

/-- The adjacent exterior logarithms for the same prefix have at most a linear gap. -/
theorem adjacent_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} [Nontrivial (Form E r)]
    [Nontrivial (Form E (r+1))] {A : I → E →L[ℝ] E}
    (p : Law I) (onto : ∀ i, Function.Surjective (A i)) :
    ∃ D ≥ 1, ∀ w, Real.log ‖pull r (cylinder A w)‖ -
      Real.log ‖pull (r+1) (cylinder A w)‖ ≤ D*w.length := by
  letI := form_finite (E := E) (r+1)
  obtain ⟨U,hU,u⟩ := product_ceiling (weighted_inj p onto r)
  obtain ⟨L,hL,l⟩ := product_floor (weighted_inj p onto (r+1))
  refine ⟨U+L+1,by linarith,fun w => ?_⟩
  rw [log_cylinder p onto,log_cylinder p onto]
  linarith [u w,l w,Nat.cast_nonneg (α := ℝ) w.length]

end Passage
end FlagRecovery.Barrier
end

/-! ### SlowGauge -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

theorem double_log_upper {x : ℝ} (h : 1 ≤ x) : loglog x ≤ 2*Real.sqrt x := by
  have hx := zero_lt_one.trans_le h
  have a : loglog x ≤ Real.log x := by
    unfold loglog
    rw [max_eq_right h]
    exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le h (by linarith [Real.log_le_sub_one_of_pos hx]))
  have b := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have e := Real.log_pow (Real.sqrt x) 2
  rw [Real.sq_sqrt hx.le,Nat.cast_ofNat] at e
  linarith

theorem wave_slope {t : ℝ} (pt : 0 < t) :
    ∃ K ≥ 0, ∀ x ≥ 0, wave x ≤ t*x + K := by
  let R := max 1 ((2/t^2)^2)
  refine ⟨wave R,wave_nonneg _,fun x px => ?_⟩
  rcases le_total x R with h|h
  · exact (wave_mono h).trans (le_add_of_nonneg_left (mul_nonneg pt.le px))
  have r := (le_max_left _ _).trans h
  have m := Real.sqrt_le_sqrt ((le_max_right _ _).trans h)
  rw [Real.sqrt_sq (by positivity)] at m
  have a := (div_le_iff₀ (by positivity : 0 < t^2)).mp m
  have l : loglog x ≤ t^2*x := (double_log_upper r).trans (by
    have u := mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg x)
    rw [mul_right_comm,Real.mul_self_sqrt px] at u
    linarith)
  refine le_trans ?_ (le_add_of_nonneg_right (wave_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [wave_sq px,mul_pow]
  linarith [mul_le_mul_of_nonneg_left l px]

theorem wave_dilation {C : ℝ} (hC : 1 ≤ C) :
    ∃ K ≥ 0, ∀ x ≥ 0, wave (C*x) ≤ (C+1)*wave x + K := by
  let R := max C (Real.exp 2)
  refine ⟨wave (C*R),wave_nonneg _,fun x hx => ?_⟩
  have pC := zero_lt_one.trans_le hC
  rcases le_total x R with h|h
  · exact (wave_mono (mul_le_mul_of_nonneg_left h pC.le)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (wave_nonneg _)))
  obtain ⟨cx,e⟩ := max_le_iff.mp h
  have p := hC.trans cx
  have px := zero_lt_one.trans_le p
  have l := Real.log_le_log (Real.exp_pos _) e
  rw [Real.log_exp] at l
  have lx : Real.log (C*x) ≤ 2*Real.log x := by
    rw [Real.log_mul pC.ne' px.ne']
    linarith [Real.log_le_log pC cx]
  have y := loglog_dyadic l (one_le_mul_of_one_le_of_one_le hC p) lx
  have eq : loglog x = Real.log (Real.log x) := by
    rw [loglog,max_eq_right p,max_eq_right (show 1 ≤ Real.log x by linarith)]
  rw [← eq] at y
  have v : 2*C ≤ (C+1)^2 := by nlinarith
  refine le_trans ?_ (le_add_of_nonneg_right (wave_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (wave_nonneg x))
  rw [wave_sq (mul_nonneg pC.le hx),mul_pow,wave_sq hx]
  linarith [mul_le_mul_of_nonneg_left y (mul_nonneg pC.le hx),
    mul_le_mul_of_nonneg_right v (mul_nonneg hx (loglog_nonneg x))]

end Passage
end FlagRecovery.Barrier
end

/-! ### GaugeBalance -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

/-- Separate the random gain d from the deterministic gauge c.
    L allows an arbitrary common cost constant on the two coverings. -/
def Pays (t D d c K : ℝ) :=
  ∀ n ≥ 0, ∀ A B L x y : ℝ, A-B ≤ D*n → x ≤ L+A → x-y ≤ L+B →
    x - t*y + c*wave y ≤ L + blend t A B + d*wave n + K

theorem fixed_balance {t D c : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (hD : 1 ≤ D) (pc : 0 < c) :
    ∃ K ≥ 0, Pays t D (c*(2*D+1)) c K := by
  have pD := zero_lt_one.trans_le hD
  have pt := ht.1
  have hd : 0 < c*(2*D+1) := by positivity
  obtain ⟨M,hm,small⟩ := wave_dilation (show 1 ≤ 2*D by linarith)
  obtain ⟨N,hn,large⟩ := wave_slope (show 0 < t/(2*c) by positivity)
  refine ⟨c*M+c*N,by positivity,fun n pn A B L x y gap first second => ?_⟩
  unfold blend
  rcases le_total y (2*D*n) with le|le
  · have e := mul_le_mul_of_nonneg_left ((wave_mono le).trans (small n pn)) pc.le
    rw [mul_add,← mul_assoc] at e
    linarith [mul_le_mul_of_nonneg_left first (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left second pt.le,mul_nonneg pc.le hn]
  · have py := (show 0 ≤ 2*D*n by positivity).trans le
    have e := mul_le_mul_of_nonneg_left (large y py) pc.le
    have eq : c*(t/(2*c)) = t/2 := by field_simp
    rw [mul_add,← mul_assoc,eq] at e
    linarith [mul_le_mul_of_nonneg_left (show A-B ≤ y/2 by linarith) pt.le,
      mul_nonneg pc.le hm,mul_nonneg hd.le (wave_nonneg n)]

theorem balance {t D d : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (hD : 1 ≤ D) (hd : 0 < d) :
    ∃ c > 0, ∃ K ≥ 0, Pays t D d c K := by
  have pD := zero_lt_one.trans_le hD
  let c := d/(2*D+1)
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨K,hK,pay⟩ := fixed_balance ht hD pc
  have eq : c*(2*D+1) = d := div_mul_cancel₀ _ (by positivity)
  rw [eq] at pay
  exact ⟨c,pc,K,hK,pay⟩

end Passage
end FlagRecovery.Barrier
end
