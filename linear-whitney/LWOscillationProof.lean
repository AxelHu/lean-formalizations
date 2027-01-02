import LWOscillationTests

/-!
Real and polynomial approximations of a single function of frequency. Too many
strict alternations force the charge comparison.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section RealAxis

open Real
namespace Tests
variable {u v w : Weight} (T : Tests u v w)

theorem axis_error {p n : ℕ} {t ξ x : ℝ} (ht : 0 < t) (hξ : 0 < ξ)
    (hp : u.omegaFn t = p*log t - log (u.M p))
    (hsize : 2*T.c*t ≤ ξ) (hx : x ∈ Icc (0:ℝ) 1)
    (hr : 4*T.c*x < v.R n) :
    |T.out p ξ p x - wave p ξ p x| ≤
      (T.B+1) * exp (w.omegaFn (ξ/T.d) - u.omegaFn t) * (1/2:ℝ)^n * ξ^p := by
  let f := fun i y => T.out p ξ i y - wave p ξ i y
  let C := (T.B+1)*exp (w.omegaFn (ξ/T.d))
  have hB := T.Bpos
  have hc := T.cpos
  have hC : 0 < C := by unfold C; positivity
  have hf : Tower f 1 := fun i y hy =>
    (T.deriv p ξ hξ i y hy).sub (wave_tower p ξ 1 i y hy)
  have hb : Bounds v f 1 C T.c := by
    intro i y hy
    apply (abs_difference _ _).trans
    apply (add_le_add (T.realAxis p ξ hξ i y hy) (T.input hξ p i y hy)).trans_eq
    unfold C
    ring
  have hd := v.decay hC hc (restrict_tower hf hx.2) (restrict_bounds hb hx.2)
    (fun i => sub_eq_zero.mpr (T.zero p ξ hξ i)) hx.1 hr p
  have hv : (2*T.c)^p * v.M p ≤ ξ^p * exp (-u.omegaFn t) :=
    (mul_le_mul_of_nonneg_left (T.uv p) (by positivity)).trans
      (peak ht (by positivity) hsize hp)
  apply hd.trans
  calc
    C * (2:ℝ)^p / 2^n * T.c^p * v.M p =
        C * (1/2:ℝ)^n * ((2*T.c)^p * v.M p) := by
          rw [div_pow, one_pow, mul_pow]
          ring
    _ ≤ C * (1/2:ℝ)^n * (ξ^p * exp (-u.omegaFn t)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by
      unfold C
      rw [sub_eq_add_neg, exp_add]
      ring

theorem axis_close {p n : ℕ} {t J L ξ x : ℝ} (g : Gap u v w t J L) (hξ : 0 < ξ)
    (hp : u.omegaFn t = p*log t - log (u.M p))
    (hsize : 2*T.c*t ≤ ξ) (hl : ξ/T.d ≤ L*t) (hx : x ∈ Icc (0:ℝ) 1)
    (hr : 4*T.c*x < v.R n) (hn : 1 ≤ n) (hz : excess v (J*t) < 2*(n:ℝ)+2)
    (hg : 8*log (4*(T.B+1)) ≤ n) :
    |T.out p ξ p x - wave p ξ p x| < ξ^p/2 := by
  have hB := T.Bpos
  have hd := g.real_upper (div_pos hξ T.dpos) hl
  apply (T.axis_error g.time hξ hp hsize hx hr).trans_lt
  have he := axis_small hn hz g.amp (by positivity : 0 < T.B+1) hg
  rw [show ξ^p/2=(1/2:ℝ)*ξ^p by ring]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  apply lt_of_le_of_lt _ he
  gcongr

end Tests

end RealAxis

section PowerAxis

open Real
namespace Tests
variable {u v w : Weight} (T : Tests u v w)

def coeff (p : ℕ) (x : ℝ) (k : ℕ) := phase p k * T.col k p x

lemma damp {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hf : 2*ξ ≤ T.r*y) (k : ℕ) :
    ξ^k / (T.r^k*v.L k) ≤ exp (v.K y) * (1/2:ℝ)^k := by
  have hr := T.rpos
  have hv := v.L_pos k
  rw [div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ hξ.le (show ξ ≤ y*(1/2)*T.r by linarith) k
  rw [mul_pow,mul_pow] at h1
  apply h1.trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_integral v hy k) (by positivity)) (by positivity)).trans_eq (by ring)

theorem term_error {p : ℕ} {t y ξ x : ℝ} (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ)
    (hp : u.omegaFn t = p*log t - log (u.M p))
    (hsize : T.a*t ≤ ξ) (hf : 2*ξ ≤ T.r*y) (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) :
    |T.coeff p x k * ξ^k| ≤
      (T.B * exp (v.K y - u.omegaFn t) * ξ^p)*(1/2:ℝ)^k := by
  have hB := T.Bpos
  have hm := v.L_pos k
  have hr := T.rpos
  have ha := T.apos
  unfold coeff
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hξ _)]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)) (pow_pos hξ k).le).trans
  apply (mul_le_mul_of_nonneg_right (T.column k p x hx) (pow_pos hξ k).le).trans
  calc
    _ = T.B * (T.a^p * u.M p) * (ξ^k / (T.r^k*v.L k)) := by ring
    _ ≤ T.B * (ξ^p * exp (-u.omegaFn t)) * (exp (v.K y) * (1/2:ℝ)^k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (peak ht ha hsize hp) hB.le)
        (T.damp hξ hy hf k) (by positivity) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,exp_add]; ring

theorem poly_close {p n : ℕ} {t J L ξ x : ℝ} (g : Gap u v w t J L)
    (hξ : 0 < ξ) (hp : u.omegaFn t = p*log t - log (u.M p))
    (hsize : T.a*t ≤ ξ) (hf : 2*ξ ≤ T.r*(J*t)) (hx : x ∈ Icc (0:ℝ) 1)
    (hn : 1 ≤ n) (hz : excess v (J*t) < 2*(n:ℝ)+2)
    (hg : 8*log (4*(T.B+1)) ≤ n) :
    |T.out p ξ p x - ∑ k ∈ range (16*n), T.coeff p x k * ξ^k| < ξ^p/2 := by
  have hB := T.Bpos
  apply (half_power_tail (f := fun k => T.coeff p x k * ξ^k) (T.series p ξ hξ p x hx)
    (T.term_error g.time (mul_pos g.J_pos g.time) hξ hp hsize hf hx) (16*n)).trans_lt
  have he := poly_small hn hz g.amp (by positivity : 0 < T.B+1) hg
  rw [show 2*(T.B * exp (v.K (J*t) - u.omegaFn t) * ξ^p)*(1/2:ℝ)^(16*n) =
    2*T.B * exp (v.K (J*t) - u.omegaFn t)*(1/2:ℝ)^(16*n) * ξ^p by ring,
    show ξ^p/2=(1/2:ℝ)*ξ^p by ring]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  apply lt_of_le_of_lt _ he
  gcongr
  · linarith
  · exact g.upper

end Tests

end PowerAxis

section Samples

open Real Alternation

lemma sample {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 16*n) {s : ℝ} (hs : 0 < s) :
    let m := 16*n
    let ξ := grid s (s/m) i
    s ≤ ξ ∧ ξ ≤ 2*s ∧ cos (ξ*(m*Real.pi/s)) = (-1:ℝ)^i := by
  have hm : (0:ℝ) < ((16*n:ℕ):ℝ) := by positivity
  have hi' : (i:ℝ) ≤ ((16*n:ℕ):ℝ) := by exact_mod_cast hi
  dsimp only [grid]
  refine ⟨le_add_of_nonneg_right (by positivity),?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hi' (div_pos hs hm).le
    rw [mul_div_cancel₀ s hm.ne'] at h
    linarith
  · rw [show (s + (i:ℝ) * (s / ((16*n:ℕ):ℝ))) * (((16*n:ℕ):ℝ) * Real.pi / s) =
          (((16*n+i:ℕ):ℝ)) * Real.pi by rw [Nat.cast_add]; field_simp,
      cos_nat_mul_pi, pow_add,pow_mul]
    norm_num

lemma strict_sign {X A P : ℝ} {i : ℕ} (ha : |A-X*(-1:ℝ)^i| < X/2)
    (hp : |A-P| < X/2) : 0 < (-1:ℝ)^i*P := by
  have hd := abs_lt.mp ha
  have he := abs_lt.mp hp
  rcases neg_one_pow_eq_or ℝ i with h|h
  · rw [h] at hd ⊢
    linarith
  · rw [h] at hd ⊢
    linarith

theorem travel {v : Weight} {n : ℕ} {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hn : 1 ≤ n) (hl : 2*(n:ℝ) ≤ excess v y) (hr : v.R n ≤ c) :
    let x := ((16*n:ℕ):ℝ) * Real.pi / (1024*c*y)
    x ∈ Icc (0:ℝ) 1 ∧ 4*c*x < v.R n := by
  have ht := excess_tail v hy n
  have hi : (n:ℝ) ≤ y*v.R n := by linarith
  have hp := Real.pi_pos
  have hm := Real.pi_lt_four
  have hq : ((16*n:ℕ):ℝ) * Real.pi < 256 * (y*v.R n) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have hn' : (0:ℝ) < n := by positivity
    linarith only [hi,hn',mul_lt_mul_of_pos_left hm hn']
  dsimp only
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hq,mul_le_mul_of_nonneg_left hr hy.le,mul_pos hc hy]
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    exact (mul_lt_mul_of_pos_left hq (by positivity : 0 < 4*c)).trans_eq (by ring)

end Samples

section Oscillation

open Real Alternation
namespace Tests

variable {u v w : Weight} (T : Tests u v w)

/-- The same polynomial cannot shadow the two estimates once the integral
exceeds the larger associated function at a sufficiently high level. -/
theorem no_large_gap {t J L : ℝ} (g : Gap u v w t J L)
    (hJ : max T.a (2*T.c) ≤ 1024*T.c*J)
    (hL : 2048*T.c*J ≤ L*T.d)
    {n : ℕ} (hn : 1 ≤ n) (hr : v.R n ≤ T.c) (hg : 8*log (4*(T.B+1)) ≤ n)
    (hlo : 2*(n:ℝ) ≤ excess v (J*t)) (hz : excess v (J*t) < 2*(n:ℝ)+2) :
    False := by
  have hq := mul_pos g.J_pos g.time
  have hc := T.cpos
  let s := 1024*T.c*(J*t)
  have hs : 0 < s := by unfold s; positivity
  let x := ((16*n:ℕ):ℝ) * Real.pi / s
  have hx : x ∈ Icc (0:ℝ) 1 ∧ 4*T.c*x < v.R n := travel hc hq hn hlo hr
  obtain ⟨p,hp⟩ := omega_attained u g.time
  apply obstruction s (s / ((16*n:ℕ):ℝ)) (T.coeff p x) (16*n)
  intro i hi
  let ξ := grid s (s / ((16*n:ℕ):ℝ)) i
  have hsample : s ≤ ξ ∧ ξ ≤ 2*s ∧ cos (ξ*x) = (-1:ℝ)^i := sample hn hi hs
  have hξ := hs.trans_le hsample.1
  have hsmall : max T.a (2*T.c) * t ≤ ξ := by
    apply le_trans _ hsample.1
    exact (mul_le_mul_of_nonneg_right hJ g.time.le).trans_eq (by unfold s;ring)
  have hlow : ξ/T.d ≤ L*t := by
    rw [div_le_iff₀ T.dpos]
    apply hsample.2.1.trans
    unfold s
    linarith only [mul_le_mul_of_nonneg_right hL g.time.le]
  have hhigh : 2*ξ ≤ T.r*(J*t) := by
    have hp' := hsample.2.1
    unfold s at hp'
    linarith only [hp',mul_le_mul_of_nonneg_right T.separation hq.le]
  have h1 := T.axis_close g hξ hp
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) g.time.le).trans hsmall) hlow hx.1 hx.2 hn hz hg
  have h2 := T.poly_close g hξ hp
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) g.time.le).trans hsmall) hhigh hx.1 hn hz hg
  rw [wave_read,hsample.2.2] at h1
  exact strict_sign h1 h2

end Tests

end Oscillation

section Rigidity

open Real

lemma omega_contact (w : Weight) (k : ℕ) :
    w.omegaFn (w.u k) = k * log (w.u k) - log (w.M k) := by
  rw [Weight.omegaFn, ← (w.lp_summable (w.positive k)).sum_add_tsum_nat_add k]
  have hz : (fun i => lp (w.u k/w.u (i+k))) = (fun _ : ℕ => (0:ℝ)) := by
    funext i
    exact lp_small (div_pos (w.positive _) (w.positive _))
      ((div_le_one (w.positive _)).mpr (w.mono (Nat.le_add_left k i)))
  rw [hz]
  simp only [tsum_zero, add_zero]
  rw [Weight.M, ← log_monomial w.positive (w.positive k)]
  refine sum_congr rfl fun i hi => lp_large ?_
  exact (one_le_div (w.positive i)).mpr (w.mono (mem_range.mp hi).le)

namespace Tests
variable {u v w : Weight} (T : Tests u v w)
include T

/-- Quantitative rigidity at the integral level. No order relation between
individual quotients of u, v and w is assumed. -/
theorem integral_control :
    ∃ (L C : ℝ), 1 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 < t → u.K t ≤ w.omegaFn (L*t) + C := by
  let J := max (exp 64) (max T.a (2*T.c) / (1024*T.c))
  let L := max J (2048*T.c*J/T.d)
  have he : exp 64 ≤ J := le_max_left _ _
  have hJ := (one_le_exp (by norm_num : (0:ℝ) ≤ 64)).trans he
  have hL : J ≤ L := le_max_left _ _
  have hj : max T.a (2*T.c) ≤ 1024*T.c*J := by
    rw [mul_comm (1024*T.c) J]
    exact (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 1024) T.cpos)).mp (le_max_right _ _)
  have hl : 2048*T.c*J ≤ L*T.d := (div_le_iff₀ T.dpos).mp (le_max_right _ _)
  obtain ⟨l,hv⟩ := v.exists_tail T.cpos
  obtain ⟨q,hq⟩ := exists_nat_gt (8*log (4*(T.B+1)))
  let m := l+q+1
  refine ⟨L,m,hJ.trans hL,by positivity,?_⟩
  intro t ht
  by_contra! h
  have hg : Gap u v w t J L :=
    ⟨T.uv,T.vw,ht,he,hL,by linarith only [h, Nat.cast_nonneg m (α := ℝ)]⟩
  have ht' := mul_le_mul_of_nonneg_right (hJ.trans hL) ht.le
  rw [one_mul] at ht'
  have ho := u.omega_mono (v := w) (fun i => (T.vw i).trans (T.uv i)) ht ht'
  have hm : (m:ℝ) < excess u t := by unfold excess; linarith only [h,ho]
  let z := excess v (J*t)
  have ha : 64 * excess u t ≤ z := hg.amp
  have hz : 0 < z := excess_positive v (mul_pos hg.J_pos ht)
  let n := ⌊z/2⌋₊
  have hn : m ≤ n := Nat.le_floor (by linarith only [ha,hm,hz] : (m:ℝ) ≤ z/2)
  have hq' : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by unfold m at hn; omega)
  have hr := (v.R_anti.antitone (show l ≤ n from by unfold m at hn; omega)).trans hv.le
  apply T.no_large_gap hg hj hl (by unfold m at hn; omega) hr (hq.le.trans hq')
  · change 2*(⌊z/2⌋₊:ℝ) ≤ z
    linarith only [Nat.floor_le (show 0 ≤ z/2 by positivity)]
  · change z < 2*(⌊z/2⌋₊:ℝ)+2
    linarith only [Nat.lt_floor_add_one (z/2)]

theorem coefficient_control :
    ∃ (L C : ℝ), 1 ≤ L ∧ 1 ≤ C ∧ ∀ k, w.M k ≤ C * L^k * u.L k := by
  obtain ⟨L,C,hL,hC,h⟩ := T.integral_control
  have hl := zero_lt_one.trans_le hL
  refine ⟨L,exp C,hL,one_le_exp hC,?_⟩
  intro k
  rcases k.eq_zero_or_pos with hk|hk
  · subst k
    have hu : u.L 0 = 1 := by simp [Weight.L,least]
    simpa [hu] using one_le_exp hC
  have hs := div_pos (w.positive k) hl
  have hc := h _ hs
  rw [mul_div_cancel₀ _ hl.ne', omega_contact] at hc
  have hd := u.dual_test hs hk
  rw [log_div (w.positive k).ne' hl.ne'] at hd
  have hm := u.L_pos k
  rw [← log_le_log_iff (w.M_pos k) (by positivity),log_mul (by positivity) hm.ne',
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow]
  linarith only [hc,hd]

end Tests

end Rigidity

end MixedWhitney.Linear
