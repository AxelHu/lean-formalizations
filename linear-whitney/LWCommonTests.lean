import LWPointCriteria
import LWOscillationTests

/-!
A small common test space and exact columns with an additional reserve of
convolution lengths.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Padding

open Real

/-- A summable reserve of box lengths. Its reciprocals are eventually
smaller than every prescribed multiple of every quotient sequence. -/
structure Padding (m : ℕ → Weight) (l : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < l i
  sum : Summable l
  cost : (∑' i, l i) ≤ 1
  small : ∀ k, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, 1/l i ≤ ε*(m k).u i

lemma reserve_single (w : Weight) {x : ℝ} (hx : 0 < x) :
    ∃ f : ℕ → ℝ, (∀ i, 0 < f i) ∧ Summable f ∧ (∑' i, f i) ≤ x ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, 1/f i ≤ ε*w.u i := by
  let γ := x/(1+√(w.R 1))
  have hp : 0 < γ := by unfold γ; positivity
  obtain ⟨hs,ht⟩ := width_sum w (n := 1) (by norm_num) (r := 1) zero_lt_one
  refine ⟨fun i => γ * width w 1 1 i,fun i => mul_pos hp (width_pos w zero_lt_one _ _),
    hs.mul_left γ,?_,?_⟩
  · rw [tsum_mul_left]
    apply (mul_le_mul_of_nonneg_left ht hp.le).trans_eq
    rw [div_one,mul_one]
    exact div_mul_cancel₀ x (by positivity)
  · intro ε he
    have h : Tendsto (fun i => 2*√(w.R i)) atTop (𝓝 0) := by
      simpa using w.R_limit.sqrt.const_mul 2
    filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds (mul_pos he hp))]
      with i hi hu
    have hd := width_pos w zero_lt_one 1 i
    have hb := inverse_width w zero_lt_one hi
    rw [div_one] at hb
    rw [mul_comm γ,← div_div,div_le_iff₀ hp]
    apply hb.trans
    rw [mul_right_comm ε]
    exact mul_le_mul_of_nonneg_right hu.le (w.positive _).le

theorem padding (m : ℕ → Weight) : ∃ l, Padding m l := by
  let x (k : ℕ) := (1/2:ℝ)*(1/2:ℝ)^k
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hx : Summable x := hg.mul_left _
  choose f hf hs hc he using
    (fun k => reserve_single (m k) (by unfold x; positivity : 0 < x k))
  have hnf (k i : ℕ) : 0 ≤ f k i := (hf k i).le
  have ht : Summable (fun k => ∑' i, f k i) :=
    hx.of_nonneg_of_le (fun k => tsum_nonneg (hnf k)) hc
  have hp : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun p => hnf p.1 p.2 : 0 ≤ Function.uncurry f)).mpr ⟨hs,ht⟩
  have hl (k i : ℕ) : f k i ≤ ∑' j, f j i :=
    (hp.prod_symm.prod_factor i).le_tsum k (fun j _ => hnf j i)
  refine ⟨fun i => ∑' k, f k i,fun i => (hf 0 i).trans_le (hl 0 i),hp.prod_symm.prod,?_,?_⟩
  · rw [hp.tsum_comm]
    apply (ht.tsum_le_tsum hc hx).trans_eq
    unfold x
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  · intro k ε hε
    filter_upwards [he k ε hε] with i hi
    exact (one_div_le_one_div_of_le (hf k i) (hl k i)).trans hi

end Padding

section Core

open scoped ContDiff

/-- Bounds at one scale on a symmetric compact interval. -/
def Window (v : Weight) (f : ℝ → ℝ) (R b C : ℝ) : Prop :=
  ∀ j x, |x| ≤ R → |iteratedDeriv j f x| ≤ C*b^j*v.M j

/-- The small test space for *both* types of projection. -/
def Core (m : ℕ → Weight) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k R b, 0 < R → 0 < b → ∃ C, 0 < C ∧ Window (m k) f R b C

def jet (f : ℝ → ℝ) (j : ℕ) := iteratedDeriv j f 0
def unitJet (n i : ℕ) : ℝ := if i = n then 1 else 0

/-- Algebraic factorization through the jet. The values off the image of
the Borel map need not be smooth, bounded or even derivative towers. -/
structure Response (m : ℕ → Weight) where
  T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ → ℝ)
  tower : ∀ f, Core m f → Tower (T (jet f)) 1
  keeps : ∀ f, Core m f → ∀ j, T (jet f) j 0 = jet f j

/-- One operator estimate on core inputs. The output is only tested on
the right half interval. -/
structure Channel {m : ℕ → Weight} (T : Response m) (v u : Weight) (b a : ℝ) where
  bpos : 0 < b
  apos : 0 < a
  R : ℝ
  B : ℝ
  Rpos : 0 < R
  Bpos : 0 < B
  bound : ∀ f, Core m f → ∀ C : ℝ, 0 < C → Window v f R b C →
    Bounds u (T.T (jet f)) 1 (B*C) a

variable {m : ℕ → Weight} {f : ℝ → ℝ}

lemma Core.of_global (hs : ContDiff ℝ ∞ f)
    (hg : ∀ k b, 0 < b → ∃ C, 0 < C ∧ LineBound (m k) f b C) :
    Core m f := by
  refine ⟨hs,?_⟩
  intro k R b _ hb
  obtain ⟨C,hC,h⟩ := hg k b hb
  exact ⟨C,hC,fun j x _ => h j x⟩

lemma Core.constant (m : ℕ → Weight) : Core m (fun _ => 1) := by
  apply of_global contDiff_const
  intro k b hb
  refine ⟨1,zero_lt_one,?_⟩
  intro j x
  rw [iteratedDeriv_const]
  split
  · subst j; simp
  · have := (m k).M_pos j
    rw [abs_zero]
    positivity

lemma core_axis {n : ℕ} (hc : Cardinal n f) : jet f = unitJet n := funext hc.origin

end Core

section ReserveCost

open Real

variable {v : Weight} {m : ℕ → Weight} {l d : ℕ → ℝ} {r ε z : ℝ}

lemma Padding.control (hl : Padding m l) (hr : 0 < r)
    (hd : ∀ i, r*l i ≤ d i) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ i in atTop, 1/d i ≤ ε*(m k).u i := by
  filter_upwards [hl.small k (ε*r) (by positivity)] with i hi
  apply (one_div_le_one_div_of_le (mul_pos hr (hl.pos i)) (hd i)).trans
  rw [mul_comm r,← div_div,div_le_iff₀ hr,mul_right_comm]
  exact hi

/-- Eventual control on the quotients costs a single finite multiplier
on products of every length. -/
lemma eventual_price (hd : ∀ i, 0 < d i) (he : 0 < ε)
    (hu : ∀ᶠ i in atTop, 1/d i ≤ ε*v.u i) (z : ℝ) :
    ∃ A, 1 ≤ A ∧ ∀ j : ℕ, (∏ i ∈ range j, 1/d i) ≤ A*ε^j*price v z j := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  let P := fun j => ∏ i ∈ range j, 1/d i
  let ratio := fun j => P j / (ε^j * price v z j)
  obtain ⟨B,hB⟩ := ((range (N+1)).finite_toSet.image ratio).bddAbove
  let A := max 1 B
  have ha : 1 ≤ A := le_max_left _ _
  have hc := zero_lt_one.trans_le ha
  refine ⟨A,ha,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases le_or_gt j N with hj|hj
    · rw [mul_assoc A,← div_le_iff₀ (mul_pos (pow_pos he _) (price_pos v z j))]
      exact (hB (mem_image_of_mem ratio (show j ∈ (↑(range (N+1)) : Set ℕ) from
        mem_range.mpr (by omega)))).trans (le_max_right _ _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hp := price_pos v z i
    rw [prod_range_succ,price_succ,pow_succ]
    apply (mul_le_mul (ih i (Nat.lt_succ_self i))
      ((hN i (by omega)).trans (mul_le_mul_of_nonneg_left (le_max_left _ z) he.le))
      (one_div_pos.mpr (hd _)).le (by positivity)).trans_eq
    ring

lemma price_omega (w : Weight) (hz : 0 < z) (j : ℕ) :
    price w z j ≤ exp (w.omegaFn z)*w.M j := by
  have h (i : ℕ) : 1*z^i ≤ exp (w.omegaFn z) * 1^i*w.M i := by
    simpa using exp_omega w hz i
  simpa using price_fixed w (exp_pos _) le_rfl h j

end ReserveCost

section CoreMask

open Real

variable {m : ℕ → Weight} {l d : ℕ → ℝ} {r D : ℝ} {χ : ℝ → ℝ} {n : ℕ}

lemma Mask.core (h : Mask r D d χ) (hr : 0 < r) (hD : 0 < D) (hl : Padding m l)
    (hd : ∀ i, r*l i ≤ d i) (hn : 0 < n) : Core m (column n χ) := by
  apply Core.of_global (h.cardinal hr n).smooth
  intro k b hb
  let ε := min 1 (b/(1+16*D))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have hy : (1+16*D)*ε ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let z := (n:ℝ)/r
  have hz : 0 < z := by unfold z; positivity
  have hm : r*z ≤ n := by unfold z; rw [mul_div_cancel₀ _ hr.ne']
  have hp (i) : 0 < d i := (mul_pos hr (hl.pos _)).trans_le (hd i)
  obtain ⟨A,hA,ha⟩ := eventual_price hp he (hl.control hr hd k he) z
  have hAp := zero_lt_one.trans_le hA
  have ha' (j : ℕ) : (∏ i ∈ range j, 1/d i) ≤ A^n*ε^j*price (m k) z j := by
    have hq := price_pos (m k) z j
    apply (ha j).trans
    gcongr
    exact le_self_pow₀ hA hn.ne'
  refine ⟨(exp 1/ε*A)^n / z^n * exp ((m k).omegaFn z),by positivity,?_⟩
  intro j x
  apply (h.production hD hAp he he' hz hm ha' j x).trans
  have hmj := (m k).M_pos j
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) hy j) (by positivity : 0 ≤ (exp 1/ε*A)^n / z^n))
    (price_omega (m k) hz j) (price_pos _ _ _).le (by positivity)).trans_eq
  ring

/-- Adjoin a common summable reserve to a prescribed list of lengths. -/
theorem core_mask (m : ℕ → Weight) (hr : 0 < r) (hn : 0 < n)
    (hd : ∀ i, 0 < d i) (hs : Summable d) (ht : (∑' i, d i) ≤ 2*r) :
    ∃ (a : ℕ → ℝ) (χ : ℝ → ℝ), Mask r 3 a χ ∧ Core m (column n χ) ∧ ∀ i, d i ≤ a i := by
  obtain ⟨l,hl⟩ := padding m
  let a (i : ℕ) := d i + r*l i
  have hh (i : ℕ) : r*l i ≤ a i := le_add_of_nonneg_left (hd _).le
  have ha (i : ℕ) : d i ≤ a i := le_add_of_nonneg_right (mul_pos hr (hl.pos _)).le
  have hap (i : ℕ) : 0 < a i := (hd _).trans_le (ha _)
  have hs' : Summable a := hs.add (hl.sum.mul_left r)
  have ht' : (∑' i, a i) ≤ 3*r := by
    unfold a
    rw [hs.tsum_add (hl.sum.mul_left r),tsum_mul_left]
    linarith only [ht,mul_le_mul_of_nonneg_left hl.cost hr.le]
  obtain ⟨χ,hχ⟩ := Box.make hr (by norm_num : (0:ℝ)<3) hap hs' ht'
  exact ⟨a,χ,hχ,hχ.core hr (by norm_num) hl hh hn,ha⟩

end CoreMask

section ScaleWeight

namespace Scale
variable (w : Weight) {a : ℝ} (ha : 0 < a)

def weight (ha : 0 < a) : Weight where
  u i := a*w.u i
  positive i := mul_pos ha (w.positive i)
  mono := fun _ _ hi => mul_le_mul_of_nonneg_left (w.mono hi) ha.le
  summable := by
    simpa only [one_div,mul_inv_rev] using w.summable.mul_right a⁻¹

lemma coefficients (j : ℕ) : (weight w ha).M j = a^j*w.M j := by
  simp only [Weight.M,weight,prod_mul_distrib,prod_const,card_range]

lemma tail (j : ℕ) : (weight w ha).R j = w.R j / a := by
  unfold Weight.R
  rw [← tsum_div_const]
  refine tsum_congr fun i => ?_
  change 1/(a*w.u (i+j)) = _
  rw [div_div,mul_comm a]

lemma levels (n : ℕ) : (weight w ha).level n = a*w.level n := by
  rw [Weight.level,tail,Weight.level,div_div_eq_mul_div]
  ring

lemma optimal (n : ℕ) : (weight w ha).L n = a^n*w.L n := by
  rw [Weight.L_product,Weight.L_product,Weight.capProduct,Weight.capProduct,levels]
  have he (i : ℕ) (_ : i ∈ range n) :
      min ((weight w ha).u i) (a*w.level n) = a*min (w.u i) (w.level n) :=
    (mul_min_of_nonneg _ _ ha.le).symm
  rw [prod_congr rfl he,prod_mul_distrib,prod_const,card_range]

end Scale

end ScaleWeight

section ExactColumn

open Real

lemma optimal_price (v : Weight) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    v.L n / v.level n^n * price v (v.level n) j ≤ exp 1^n * v.M j := by
  have hc (i : ℕ) (hi : i ≤ n) :
      (1:ℝ)^n*v.L n ≤ 1 * 1^i * v.M i * v.level n^(n-i) := by
    simpa [Weight.level] using v.L_le n hi
  have he := R.price (P := v.L) le_rfl zero_lt_one hn hc j
  rw [← exp_nat_mul,mul_one]
  simpa using he

theorem exact_column (m : ℕ → Weight) (v : Weight) {n : ℕ} (hn : 0 < n) :
    ∃ g, Core m g ∧ Cardinal n g ∧ LineBound v g 49 ((exp 1*exp 1)^n/v.L n) := by
  let r := v.R (n-1)
  have hr := v.R_pos (n-1)
  let d := fun i => 1/v.d r i
  have hp (i : ℕ) : 0 < d i := one_div_pos.mpr (v.d_pos _ _)
  obtain ⟨a,χ,hχ,hc,ha⟩ := core_mask m hr hn hp (v.d_summable r) (v.length_sum hr)
  refine ⟨column n χ,hc,hχ.cardinal hr n,?_⟩
  have hc' (k : ℕ) : (∏ i ∈ range k, 1/a i) ≤
      (1:ℝ)^n * 1^k * price v (v.level n) k := by
    apply (prod_le_prod (s := range k)
      (fun i _ => (one_div_pos.mpr ((hp i).trans_le (ha i))).le)
      (fun i _ => one_div_le_one_div_of_le (hp i) (ha i))).trans_eq
    simp [d,r,Weight.d,order_contact v hn,price,Weight.level]
  have hm : r * v.level n ≤ n := by
    unfold r
    rw [Weight.level,mul_div_cancel₀ _ hr.ne']
  intro j x
  have hi := hχ.production (by norm_num) zero_lt_one zero_lt_one le_rfl
    (v.level_pos hn) hm hc' j x
  rw [div_one,mul_one,mul_one,show (1+16*3:ℝ) = 49 by norm_num] at hi
  apply hi.trans
  have hu := v.L_pos n
  calc
    _ = (exp 1^n*49^j/v.L n) *
        (v.L n/v.level n^n*price v (v.level n) j) := by field_simp
    _ ≤ exp 1^n*49^j/v.L n * (exp 1^n*v.M j) :=
      mul_le_mul_of_nonneg_left (optimal_price v hn j) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end ExactColumn

section CoreTest

open Real

def overhead := (49:ℝ)*exp 1*exp 1

lemma overhead_pos : 0 < overhead := by unfold overhead; positivity

theorem optimized_test (m : ℕ → Weight) (v : Weight) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ g, Core m g ∧ jet g = unitJet n ∧
      LineBound v g b (1/((b/overhead)^n*v.L n)) := by
  rcases n.eq_zero_or_pos with hn|hn
  · subst n
    refine ⟨fun _ => 1,Core.constant m,core_axis cardinal_constant,?_⟩
    intro j x
    have he : v.L 0 = 1 := by simp [Weight.L,least]
    rw [iteratedDeriv_const,pow_zero,he,mul_one,div_one,one_mul]
    split
    · subst j; simp
    · rw [abs_zero]; exact (mul_pos (pow_pos hb _) (v.M_pos _)).le
  have ht : 0 < b/49 := by positivity
  obtain ⟨g,hg,hc,hl⟩ := exact_column m (Scale.weight v ht) hn
  refine ⟨g,hg,core_axis hc,?_⟩
  intro j x
  apply (hl j x).trans_eq
  rw [Scale.coefficients,Scale.optimal,overhead,
    show b/(49*exp 1*exp 1) = b/49/(exp 1*exp 1) by ring,
    ← mul_assoc, mul_assoc _ (49^j),← mul_pow,show 49*(b/49) = b by ring,div_pow (b/49),
    ← div_div 1 _ (v.L n),div_div_eq_mul_div (1:ℝ)]
  ring

variable {m : ℕ → Weight} {T : Response m} {v u : Weight} {b a : ℝ}

theorem Channel.column (h : Channel T v u b a) (n j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |T.T (unitJet n) j x| ≤ h.B*a^j*u.M j / ((b/overhead)^n*v.L n) := by
  obtain ⟨g,hg,he,hc⟩ := optimized_test m v h.bpos n
  have hp := div_pos h.bpos overhead_pos
  have hn := v.L_pos n
  have ht := h.bound g hg _ (by positivity) (fun j t _ => hc j t) j x hx
  rw [← he]
  exact ht.trans_eq (by ring)

theorem Response.unit (T : Response m) (n : ℕ) :
    Tower (T.T (unitJet n)) 1 ∧ ∀ j, T.T (unitJet n) j 0 = unitJet n j := by
  obtain ⟨g,hg,he,_⟩ := optimized_test m (m 0) zero_lt_one n
  rw [← he]
  exact ⟨T.tower g hg,T.keeps g hg⟩

end CoreTest

end MixedWhitney.Linear
