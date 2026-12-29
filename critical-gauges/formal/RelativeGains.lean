import MinimalOrbit
import PositiveWords
import EllipticCase
import OperatorGrowth
import PersistentDirections

/-! ### RatioPayment -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def lagged (x y : V) (a : ℝ) (B : V →L[ℝ] V) : ℝ :=
  if ‖B x‖ ≤ a * ‖B y‖ then 1 else 0

theorem lagged_pos (x y : V) (a : ℝ) (B : V →L[ℝ] V) : 0 ≤ lagged x y a B := by
  unfold lagged
  split <;> norm_num

theorem Aligns.charge_word (h : Aligns p T m) {a : ℝ} (ha : 0 < a)
    {x y : V} {B : V →L[ℝ] V} (small : ‖B x‖ ≤ a/(m:ℝ) * ‖B y‖)
    (C : V →L[ℝ] V) :
    ∃ w : List I, w.length ≤ m ∧ 1 ≤ (m:ℝ)*p.weight w ∧
        lagged x y a (C*(prodOp T w*B)) = 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast h.1
  have emp : 1 ≤ (m:ℝ)*p.weight [] := by
    rw [Law.weight,mul_one]; exact_mod_cast h.1
  by_cases hc : C = 0
  · exact ⟨[],Nat.zero_le _,emp,by simp [hc,lagged]⟩
  by_cases hy : B y = 0
  · rw [hy,norm_zero,mul_zero] at small
    have z : B x = 0 := norm_le_zero_iff.mp small
    exact ⟨[],Nat.zero_le _,emp,by simp [lagged,prodOp,hy,z]⟩
  obtain ⟨w,len,pr,align⟩ := h.2 (B y) C hy hc
  refine ⟨w,len,pr,if_pos ?_⟩
  calc
    _ ≤ ‖C‖ * ‖prodOp T w (B x)‖ := C.le_opNorm _
    _ ≤ ‖C‖ * (‖prodOp T w‖ * (a/(m:ℝ) * ‖B y‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((prodOp T w).le_opNorm _).trans (mul_le_mul_of_nonneg_left small (norm_nonneg _))
    _ = (a/(m:ℝ)) * (‖prodOp T w‖*‖C‖*‖B y‖) := by ring
    _ ≤ (a/(m:ℝ)) * ((m:ℝ) * ‖C (prodOp T w (B y))‖) :=
        mul_le_mul_of_nonneg_left align (by positivity)
    _ = a * ‖C (prodOp T w (B y))‖ := by field_simp
    _ = _ := rfl

/-- Bound the probability of ever lagging by a sum of m+1 terminal
    probabilities, even when the horizon is arbitrarily large. -/
theorem Aligns.ratio (h : Aligns p T m) {a : ℝ} (ha : 0 < a)
    (x y : V) (n : ℕ) :
    1 ≤ ratioLive p T x y (a/m) n + charge p T (lagged x y a) m n 1 := by
  let P := opChain p T
  have k := pay_once P (fun _ => 1) (fun B => ‖B x‖ - a/(m:ℝ) * ‖B y‖)
    (charge p T (lagged x y a) m) (charge_pos p T (lagged_pos x y a) m)
    (charge_harmonic _ _ _ _) (fun j _ _ he => payment (lagged_pos x y a)
      (h.charge_word ha (sub_nonpos.mp he)) j) n 1
  have l : P.live (fun _ => 1) n 1 = 1 :=
    no_exit P (F := fun _ => 1) (A := fun _ => True) (fun _ _ _ => trivial) (fun _ _ => one_pos) n trivial
  rw [l] at k
  unfold P at k
  rw [ratio_product] at k
  exact k

end Passage
end FlagRecovery.Barrier
end

/-! ### LagAverage -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

theorem sum_lag (p : Law I) (inj : ∀ i, Function.Injective (T i))
    {N : ℕ} {v z : Fin N → V} {a d : ℝ}
    (h : ∀ B : V →L[ℝ] V, Function.Injective B →
      ∑ k, lagged (v k) (z k) a B ≤ d) (m n : ℕ) :
    ∑ k, charge p T (lagged (v k) (z k) a) m n 1 ≤ (m:ℝ)*((m+1:ℕ) * d) := by
  unfold charge
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _j ∈ range (m+1), d := by
      apply sum_le_sum
      intro j _
      rw [← time_sum (opChain p T) univ (fun k => lagged (v k) (z k) a)]
      exact (op_on (p := p) (G := fun _ => d) inj h _).trans_eq (Chain.time_const _ _ _ _)
    _ = _ := by simp

theorem Aligns.select (h : Aligns p T m) (inj : ∀ i, Function.Injective (T i))
    {a : ℝ} (ha : 0 < a) {N : ℕ} {v z : Fin N → V} {d : ℝ}
    (large : (m:ℝ)*((m+1:ℕ) * d) < (N:ℝ)/2)
    (count : ∀ B : V →L[ℝ] V, Function.Injective B →
      ∑ k, lagged (v k) (z k) a B ≤ d) (n : ℕ) :
    ∃ j, 1/2 ≤ ratioLive p T (v j) (z j) (a/m) n := by
  by_contra! bad
  have avg : (∑ _ : Fin N, (1/2:ℝ)) ≤
      ∑ j, charge p T (lagged (v j) (z j) a) m n 1 := by
    refine sum_le_sum fun j _ => ?_
    linarith [h.ratio ha (v j) (z j) n,bad j]
  have b := avg.trans (sum_lag p inj count m n)
  exact large.not_ge (by simpa [div_eq_mul_inv] using b)

end Passage
end FlagRecovery.Barrier
end

/-! ### LoopPosition -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Irreducible Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {U W : Submodule ℝ V}

open Filter Topology

private theorem scale_lag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hy : ‖y‖ ≤ R) (f : E →L[ℝ] V) (B : V →L[ℝ] V) :
    lagged (f x) (f y) (a/R) B ≤ smallImage x a (B.comp f) := by
  let C : E →L[ℝ] V := B.comp f
  unfold lagged smallImage
  split
  next h =>
    have k : ‖C x‖ ≤ a * ‖C‖ := calc
      _ ≤ (a/R) * ‖C y‖ := h
      _ ≤ (a/R) * (‖C‖ * R) := by
        gcongr
        exact (C.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      _ = _ := by field_simp
    rw [if_pos k]
  next => split <;> norm_num

/-- Each starting direction can be spread out inside its own subspace.
    Using the very same prefix on the denominator costs a bounded factor. -/
theorem LeastOrbit.positions [FiniteDimensional ℝ V] (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) {x : W} (hx : x ≠ 0) (y : W) (N : ℕ) :
    ∃ (w : Fin N → List I) (a : ℝ), 0 < a ∧
    ∀ᶠ z : W × W in 𝓝 (x,y), ∀ B : V →L[ℝ] V, Function.Injective B →
      ∑ j, lagged (prodOp T (w j) z.1) (prodOp T (w j) z.2) a B ≤
        (finrank ℝ W:ℝ) := by
  obtain ⟨L,a,ha,spread⟩ := nearby_images V (h.strong inj) hx N
  choose w hw using fun j => loop_word (L j)
  let D (j) := prodOp (loopAct T W) (L j)
  let R := ∑ j, ‖D j y‖
  have pos : 0 < R + 1 := by unfold R; positivity
  have near (j) : ∀ᶠ z : W × W in 𝓝 (x,y), ‖D j z.2‖ < R + 1 := by
    have ct : Continuous (fun z : W × W => ‖D j z.2‖) :=
      ((D j).continuous.comp continuous_snd).norm
    have le : ‖D j y‖ ≤ R :=
      single_le_sum (f := fun k => ‖D k y‖) (fun _ _ => norm_nonneg _) (mem_univ j)
    exact (ct.tendsto (x,y)).eventually (Iio_mem_nhds (le.trans_lt (lt_add_one _)))
  refine ⟨fun j => (w j).val,_,div_pos ha pos,?_⟩
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually spread,
    eventually_all.mpr near] with z hz small
  intro B hb
  have live : B.comp W.subtypeL ≠ 0 := by
    intro he
    have bad : B x = 0 := DFunLike.congr_fun he x
    exact hx (Subtype.ext (hb (bad.trans (map_zero B).symm)))
  refine (sum_le_sum ?_).trans (hz _ live)
  intro j _
  simp only [hw]
  exact scale_lag ha pos (small j).le W.subtypeL B

end Passage
end FlagRecovery.Barrier
end

/-! ### LogRatios -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def gap (z : V × V) := height z.1 - height z.2

theorem lag_log (inj : ∀ i, Function.Injective (T i)) {x y : V} (hx : x ≠ 0)
    (hy : y ≠ 0) {a : ℝ} (ha : 0 < a) {B : ℝ} (buffer : -Real.log a ≤ B)
    (n : ℕ) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ratioLive p T (‖x‖⁻¹ • u) (‖y‖⁻¹ • v) a n ≤
      (pairs p T).live (fun t => gap t - (gap (x,y)-B)) n (u,v) := by
  have test (w z : V) (hn : w ≠ 0) (hm : z ≠ 0)
      (h : 0 < ‖‖x‖⁻¹ • w‖ - a * ‖‖y‖⁻¹ • z‖) :
      0 < gap (w,z) - (gap (x,y)-B) := by
    have px := norm_pos_iff.mpr hx
    have py := norm_pos_iff.mpr hy
    have pz := norm_pos_iff.mpr hm
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr px),
      abs_of_pos (inv_pos.mpr py)] at h
    have g := Real.log_lt_log (mul_pos ha (mul_pos (inv_pos.mpr py) pz)) (sub_pos.mp h)
    rw [Real.log_mul ha.ne' (by positivity), Real.log_mul (inv_ne_zero py.ne') pz.ne',
      Real.log_mul (inv_ne_zero px.ne') (norm_ne_zero_iff.mpr hn),Real.log_inv,Real.log_inv] at g
    simp only [gap,height]
    linarith
  unfold ratioLive
  induction n generalizing u v with
  | zero =>
    by_cases h : 0 < ‖‖x‖⁻¹ • u‖ - a * ‖‖y‖⁻¹ • v‖
    · simp only [Chain.live,if_pos h,if_pos (test _ _ hu hv h),le_refl]
    simp only [Chain.live,if_neg h]
    split <;> norm_num
  | succ n ih =>
    by_cases h : 0 < ‖‖x‖⁻¹ • u‖ - a * ‖‖y‖⁻¹ • v‖
    · simp only [Chain.live,if_pos h,if_pos (test _ _ hu hv h),Chain.step,pairs,Law.run,map_smul]
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (ih (preserves inj u hu i) (preserves inj v hv i)) (p.pos i).le
    rw [live_stop (pairs p T) (fun z => ‖z.1‖ - a*‖z.2‖)
      (s := (‖x‖⁻¹ • u, ‖y‖⁻¹ • v)) (le_of_not_gt h)]
    exact live_nonneg _ _ _ _

theorem jump_height [FiniteDimensional ℝ V] (inj : ∀ i, Function.Injective (T i)) :
    ∃ J > 0, ∀ x : V, x ≠ 0 → ∀ i, |height (T i x) - height x| ≤ J := by
  obtain ⟨J,hJ,lo⟩ := height_lower inj
  let u := ∑ i, |height (T i)|
  have pu : 0 ≤ u := by unfold u; positivity
  refine ⟨J+u+1,by positivity,fun x hx i => abs_le.mpr ⟨by linarith [lo _ hx i],?_⟩⟩
  have hn := preserves inj _ hx i
  have nz : T i ≠ 0 := fun he => hn (by rw [he];rfl)
  have high := Real.log_le_log (norm_pos_iff.mpr hn) ((T i).le_opNorm x)
  rw [Real.log_mul (norm_ne_zero_iff.mpr nz) (norm_ne_zero_iff.mpr hx)] at high
  have b : height (T i) ≤ u := (le_abs_self _).trans (single_le_sum
    (f := fun k => |height (T k)|) (fun _ _ => abs_nonneg _) (mem_univ i))
  unfold height at b ⊢
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### RatioSurvival -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

private theorem norm_unit {E : Type*} [NormedAddCommGroup E] (x : E) :
    x ∈ Metric.sphere (0:E) 1 ↔ ‖x‖ = 1 := by rw [Metric.mem_sphere,dist_zero_right]

variable [FiniteDimensional ℝ V]

theorem LeastOrbit.same_piece (orbit : LeastOrbit T W) (inj : ∀ i, Function.Injective (T i))
    (p : Law I) (simple : SimpleAction T) :
    ∃ r > 0, ∀ x y : V, x ∈ W → y ∈ W → ‖x‖ = 1 → ‖y‖ = 1 →
      ∀ n, r ≤ ratioLive p T x y r n := by
  obtain ⟨m,h⟩ := aligns p simple
  have hm := h.1
  let d : ℝ := finrank ℝ W
  obtain ⟨N,k⟩ := exists_nat_gt ((m:ℝ)*((m+1:ℕ) * d)*2)
  have large : (m:ℝ)*((m+1:ℕ) * d) < (N:ℝ)/2 := by linarith
  have nonzero : 0 < N := by
    have hn : 0 ≤ (m:ℝ)*((m+1:ℕ) * d)*2 := by unfold d; positivity
    exact_mod_cast hn.trans_lt k
  have hn : (univ : Finset (Fin N)).Nonempty := ⟨⟨0,nonzero⟩,mem_univ _⟩
  let K := Metric.sphere (0 : W) 1
  let A (z : W × W) (r : ℝ) := ∀ n, r ≤ ratioLive p T z.1 z.2 r n
  have mono (z) {a b : ℝ} (_ : 0 < a) (hab : a ≤ b) (h : A z b) : A z a :=
    fun n => hab.trans ((h n).trans (ratio_mono p T hab n z.1 z.2))
  have near (z : W × W) (hz : z ∈ K ×ˢ K) : ∃ r > 0, ∀ᶠ u in 𝓝 z, A u r := by
    have nz : z.1 ≠ 0 := norm_pos_iff.mp (by
      rw [show ‖z.1‖ = 1 from (norm_unit _).mp hz.1]
      exact one_pos)
    have nv : (z.1:V) ≠ 0 := fun e => nz (Subtype.ext e)
    obtain ⟨w,a,ha,spread⟩ := orbit.positions inj nz z.2 N
    have hu : 0 < a/(m:ℝ) := by positivity
    choose t ht hnear using fun j => ratio_prefix p inj (y := (z.2:V)) nv hu (w j)
    let c (j : Fin N) := min (t j) (p.weight (w j) * (1/2))
    have pc (j : Fin N) : 0 < c j := lt_min (ht j)
      (mul_pos (p.weight_pos _) (by norm_num))
    have ct : Continuous (fun v : W × W => ((v.1:V),(v.2:V))) := by fun_prop
    refine ⟨univ.inf' hn c,(lt_inf'_iff _).mpr (fun j _ => pc j),?_⟩
    filter_upwards [spread,(ct.tendsto z).eventually (eventually_all.mpr hnear)] with v hv high
    intro n
    obtain ⟨j,hj⟩ := h.select inj ha large hv n
    have le : univ.inf' hn c ≤ c j := inf'_le c (mem_univ j)
    exact (le.trans (min_le_right _ _)).trans
      ((mul_le_mul_of_nonneg_left hj (p.weight_pos _).le).trans
        ((high j n).trans (ratio_mono p T (le.trans (min_le_left _ _)) n _ _)))
  letI : ProperSpace W := FiniteDimensional.proper ℝ _
  have hc : IsCompact K := isCompact_sphere _ _
  obtain ⟨r,hr,hK⟩ := compact_lower (hc.prod hc) A mono near
  refine ⟨r,hr,fun x y hx hy tx ty => hK (⟨x,hx⟩,⟨y,hy⟩) ?_⟩
  constructor
  · exact (norm_unit (⟨x,hx⟩ : W)).mpr tx
  · exact (norm_unit (⟨y,hy⟩ : W)).mpr ty

end Passage
end FlagRecovery.Barrier
end

/-! ### GainBudget -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

def gain (p : Law I) (T : I → V →L[ℝ] V) (n : ℕ) (x : V) :=
  (vectors p T).atTime height n x - height x

def piece (T : I → V →L[ℝ] V) (W : Submodule ℝ V) (x : V) : Prop :=
  x ≠ 0 ∧ ∃ U ∈ trips T W, x ∈ U

omit [Fintype I] in
theorem piece.stays {x : V} (hx : piece T W x)
    (inj : ∀ i, Function.Injective (T i)) (w : List I) :
    piece T W (prodOp T w x) := by
  obtain ⟨nz,U,hU,hxU⟩ := hx
  exact ⟨fun e => nz (prod_inj inj w (e.trans (map_zero _).symm)),
    _,visit_stays hU w,mem_visit hxU⟩

omit [Fintype I] in
theorem piece_step (inj : ∀ i, Function.Injective (T i))
    (x : V) (hx : piece T W x) (i : I) : piece T W (T i x) := by
  simpa only [prodOp,one_mul] using hx.stays inj [i]

/-- Time-horizon changes, including comparison after a starting word. -/
theorem step_gain_lower {J : ℝ} (inj : ∀ i, Function.Injective (T i))
    (jump : ∀ x : V, x ≠ 0 → ∀ i, |height (T i x) - height x| ≤ J)
    (p : Law I) (n : ℕ) (x : V) (hx : x ≠ 0) :
    gain p T n x - 2*J ≤ (vectors p T).step (gain p T n) x := by
  let P := vectors p T
  have bounds (y : V) (hy : y ≠ 0) :
      height y - J ≤ P.step height y ∧ P.step height y ≤ height y + J := by
    constructor
    · rw [← P.step_const (height y-J) y]
      exact P.step_mono fun i => by
        change height y - J ≤ height (T i y)
        linarith [(abs_le.mp (jump _ hy i)).1]
    rw [← P.step_const (height y+J) y]
    exact P.step_mono fun i => by
      change height (T i y) ≤ height y + J
      linarith [(abs_le.mp (jump _ hy i)).2]
  have k := time_on P (A := (· ≠ 0)) (preserves inj)
    (F := fun y => height y-J) (G := P.atTime height 1)
    (fun y hy => (bounds y hy).1) n hx
  rw [time_then,Chain.time_sub] at k
  simp only [Chain.time_const,Chain.time_succ] at k
  change P.atTime height n x - height x - 2*J ≤
    P.step (fun y => P.atTime height n y - height y) x
  rw [Chain.step_sub]
  linarith [(bounds x hx).2]

theorem gain_budget {J M : ℝ} (inj : ∀ i, Function.Injective (T i))
    (jump : ∀ x : V, x ≠ 0 → ∀ i, |height (T i x) - height x| ≤ J)
    (p : Law I) (n : ℕ) (cap : ∀ x, piece T W x → gain p T n x ≤ M)
    (w : List I) {x : V} (hx : piece T W x) :
    p.weight w * (M - gain p T n (prodOp T w x)) ≤
      M - gain p T n x + w.length * (2*J) := by
  let P := vectors p T
  let f (y : V) := max (M-gain p T n y) 0
  have b (k : ℕ) (y : V) (hy : piece T W y) :
      P.atTime f k y ≤ M - gain p T n y + k*(2*J) := by
    induction k generalizing y with
    | zero => simpa only [Chain.time_zero,f,max_eq_left (sub_nonneg.mpr (cap _ hy)),
        Nat.cast_zero,zero_mul,add_zero] using (le_refl (M - gain p T n y))
    | succ k ih =>
      have e := P.step_mono (s := y) (f := P.atTime f k)
        (g := fun z => M - gain p T n z + k*(2*J))
        (fun i => ih _ (piece_step inj y hy i))
      rw [Chain.step_add,Chain.step_const,Chain.step_sub,Chain.step_const] at e
      rw [Chain.time_succ,Nat.cast_succ]
      linarith [show gain p T n y - 2*J ≤ P.step (gain p T n) y from
        step_gain_lower inj jump p n _ hy.1]
  have one := p.one_path (fun i y => T i y) w f (fun _ => le_max_right _ _) x
  rw [app] at one
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (p.weight_pos w).le).trans
    (one.trans (b _ _ hx))

end Passage
end FlagRecovery.Barrier
end

/-! ### OrbitGaps -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

/-- Admissible pairs lie in one and the same member of a finite orbit. -/
def together (T : I → V →L[ℝ] V) (W : Submodule ℝ V) (z : V × V) : Prop :=
  z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ ∃ U ∈ trips T W, z.1 ∈ U ∧ z.2 ∈ U

theorem pair_step (inj : ∀ i, Function.Injective (T i))
    (z : V × V) (ok : together T W z) (i : I) :
    together T W ((pairs p T).move z i) := by
  obtain ⟨hz,hv,U,hU,hx,hy⟩ := ok
  refine ⟨preserves inj _ hz i,preserves inj _ hv i,_,visit_stays hU [i],?_,?_⟩
  · simpa only [prodOp,one_mul] using (mem_visit (T := T) (w := [i]) hx)
  · simpa only [prodOp,one_mul] using (mem_visit (T := T) (w := [i]) hy)

theorem LeastOrbit.relative [FiniteDimensional ℝ V] (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) (p : Law I) (simple : SimpleAction T) :
    ∃ q B J, Sustained (pairs p T) gap (together T W) q B J := by
  classical
  letI : Fintype (trips T W) := h.finite.fintype
  letI : Nonempty (trips T W) := ⟨⟨W,trip_self T W⟩⟩
  choose r hr surv using fun U : trips T W =>
    (h.member inj U.property).same_piece inj p simple
  let q := univ.inf' univ_nonempty r
  have hq : 0 < q := (lt_inf'_iff _).mpr (fun j _ => hr j)
  obtain ⟨J,pos,jump⟩ := jump_height inj
  refine ⟨q,|Real.log q|+1,2*J,hq,by positivity,by positivity,pair_step inj,?_,?_⟩
  · intro z ok i
    change height z.1 - height z.2 - 2*J ≤ height (T i z.1) - height (T i z.2)
    linarith [(abs_le.mp (jump _ ok.1 i)).1,(abs_le.mp (jump _ ok.2.1 i)).2]
  · rintro ⟨x,y⟩ ⟨hx,hy,U,hU,hxU,hyU⟩ n
    let j : trips T W := ⟨U,hU⟩
    have le : q ≤ r j := inf'_le r (mem_univ _)
    have g := surv j _ _ (U.smul_mem _ hxU) (U.smul_mem _ hyU) (normalize hx) (normalize hy) n
    exact ((le.trans g).trans (ratio_mono p T le _ _ _)).trans
      (lag_log inj hx hy hq ((neg_le_abs _).trans (le_add_of_nonneg_right one_pos.le)) _ hx hy)

theorem gain_diff (p : Law I) (T : I → V →L[ℝ] V) (n : ℕ) (x y : V) :
    gain p T n y - gain p T n x =
      gap (x,y) - (pairs p T).atTime gap n (x,y) := by
  have a := p.transport (fun i (z : V × V) => (T i z.1, T i z.2))
    (fun i v => T i v) Prod.fst (fun _ _ => rfl) height n (x,y)
  have b := p.transport (fun i (z : V × V) => (T i z.1, T i z.2))
    (fun i v => T i v) Prod.snd (fun _ _ => rfl) height n (x,y)
  unfold gain pairs vectors gap
  rw [Chain.time_sub]
  simp only [Function.comp_def] at a b
  simp only [a,b]
  ring

theorem LeastOrbit.gain_diff_le [FiniteDimensional ℝ V] (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) (p : Law I) (simple : SimpleAction T) :
    ∃ D ≥ 0, ∀ n x y, together T W (x,y) →
      gain p T n y - gain p T n x ≤ D := by
  obtain ⟨q,B,J,H⟩ := h.relative inj p simple
  refine ⟨(B+J)/q,div_nonneg (add_nonneg H.buffer.le H.bound) H.prob.le,fun n x y ok => ?_⟩
  rw [gain_diff]
  have a := (pairs p T).time_mono
    (f := fun z => gap (x,y) - gap z) (g := deficit gap (gap (x,y)))
    (fun z => le_max_left _ _) n (x,y)
  simp only [Chain.time_sub,Chain.time_const] at a
  exact a.trans (H.downside n ok)

end Passage
end FlagRecovery.Barrier
end

/-! ### OrbitOscillation -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {p : Law I} {m : ℕ} {W : Submodule ℝ V}

/-- Uniformly bounded oscillation of expected log gains on the whole
    union of the pieces. No irreducibility for any fixed block length. -/
theorem LeastOrbit.oscillation [FiniteDimensional ℝ V] (h : LeastOrbit T W)
    (inj : ∀ i, Function.Injective (T i)) (p : Law I) (simple : SimpleAction T) :
    ∃ C ≥ 0, ∀ n x y, piece T W x → piece T W y →
      gain p T n x - gain p T n y ≤ C := by
  classical
  obtain ⟨J,hJ,jump⟩ := jump_height inj
  obtain ⟨D,hD,diff⟩ := h.gain_diff_le inj p simple
  let A := trips T W
  letI : Fintype A := h.finite.fintype
  letI : Nonempty A := ⟨⟨W,trip_self T W⟩⟩
  choose z hz nz using fun U : A =>
    Submodule.exists_mem_ne_zero_of_ne_bot (h.member inj U.property).nz
  have reach (U V' : A) : ∃ w, visit T w U.val = V'.val := by
    have e : V'.val ∈ trips T U.val := by
      rw [trips_eq inj h.finite U.property]
      exact V'.property
    exact e
  choose w hw using reach
  let K (e : A × A) :=
    (D + (w e.1 e.2).length * (2*J)) / p.weight (w e.1 e.2)
  let M := ∑ e, K e
  have pos (e) : 0 ≤ K e := div_nonneg
    (add_nonneg hD (by positivity)) (p.weight_pos _).le
  have bound : 0 ≤ M := sum_nonneg fun e _ => pos e
  refine ⟨2*D+M,by positivity,fun n x y ox oy => ?_⟩
  let g (U : A) := gain p T n (z U)
  obtain ⟨a,_,hi⟩ := exists_max_image univ g univ_nonempty
  obtain ⟨b,_,lo⟩ := exists_min_image univ g univ_nonempty
  have more (v) (ov : piece T W v) : gain p T n v ≤ g a + D := by
    obtain ⟨nv,U,hu,hv⟩ := ov
    let u : A := ⟨U,hu⟩
    have d := diff n (z u) v ⟨nz _,nv,U,hu,hz u,hv⟩
    have key := hi u (mem_univ _)
    unfold g at key ⊢
    linarith
  have less (v) (ov : piece T W v) : g b ≤ D + gain p T n v := by
    obtain ⟨nv,U,hu,hv⟩ := ov
    let u : A := ⟨U,hu⟩
    exact (lo u (mem_univ _)).trans (sub_le_iff_le_add.mp
      (diff n v (z u) ⟨nv,nz _,U,hu,hv,hz u⟩))
  let u := w a b
  have oa : piece T W (z a) := ⟨nz _,_,a.property,hz a⟩
  have paid := gain_budget inj jump p n more u oa
  have ob : prodOp T u (z a) ∈ b.val := by
    rw [← hw a b]
    exact mem_visit (hz a)
  have same := diff n (z b) (prodOp T u (z a))
    ⟨nz _,(oa.stays inj u).1,_,b.property,hz b,ob⟩
  have l : g a - g b ≤ K (a,b) := by
    apply (le_div_iff₀ (p.weight_pos _)).mpr
    change (g a-g b)*p.weight u ≤ D+u.length*(2*J)
    have c : g a-g b ≤ g a+D-gain p T n (prodOp T u (z a)) := by
      unfold g
      linarith
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left c (p.weight_pos u).le).trans (paid.trans ?_)
    unfold g
    linarith
  have q : g a - g b ≤ M :=
    l.trans (single_le_sum (f := K) (fun e _ => pos e) (mem_univ (a,b)))
  linarith [more _ ox,less _ oy]

end Passage
end FlagRecovery.Barrier
end
