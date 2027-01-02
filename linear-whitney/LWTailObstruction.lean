import LWComparison

/-!
Positive exponential data at an endpoint. Two scales force strong
nonquasianalyticity.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section ProbeExponential

open Real

/-- One-sided test functions may majorize the entire exponential jet.
There is no additivity assumption, even between different frequencies. -/
structure Exponentials where
  F : ℝ → ℕ → ℝ → ℝ
  tower : ∀ ξ, 0 < ξ → Tower (F ξ) 1
  positive : ∀ ξ, 0 < ξ → ∀ j, ξ^j ≤ F ξ j 0

def Strong (w : Weight) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, w.u n * w.R n ≤ C*((n:ℝ)+1)

namespace Exponentials

def estimate (g : Exponentials) (w : Weight) (b a B : ℝ) :=
  0 < b ∧ 0 < a ∧ 0 < B ∧
    ∀ ξ, 0 < ξ → Bounds w (g.F ξ) 1 (B * exp (w.K (ξ/b))) a

def forward (g : Exponentials) (w : Weight) :=
  ∀ b, 0 < b → ∃ a B, g.estimate w b a B

def backward (g : Exponentials) (w : Weight) :=
  ∀ a, 0 < a → ∃ b B, g.estimate w b a B

variable {g : Exponentials} {w : Weight} {a b d c B : ℝ}

lemma estimate.shrink (h : g.estimate w b a B) (hd : 0 < d) (hdb : d ≤ b) :
    g.estimate w d a B := by
  obtain ⟨hb,ha,hB,h⟩ := h
  refine ⟨hd,ha,hB,?_⟩
  intro ξ hξ j x hx
  have hk : w.K (ξ/b) ≤ w.K (ξ/d) := by
    apply ((w.beta_summable (div_pos hξ hb))).tsum_le_tsum _
      (w.beta_summable (div_pos hξ hd))
    intro i
    have hi := w.positive i
    exact beta_mono (by positivity) (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hξ.le hd hdb) hi.le)
  have hm := w.M_pos j
  apply (h ξ hξ j x hx).trans
  gcongr

def model (ξ : ℝ) (j : ℕ) (x : ℝ) := ξ^j * exp (ξ*x)
def deficit (g : Exponentials) (ξ : ℝ) (j : ℕ) (x : ℝ) := model ξ j x - g.F ξ j x

lemma model_diff (ξ : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (model ξ j) (model ξ (j+1) x) x := by
  convert (((hasDerivAt_id' x).const_mul ξ).exp.const_mul (ξ^j)) using 1
  rw [model,pow_succ]
  ring

lemma deficit_tower (g : Exponentials) {ξ : ℝ} (hξ : 0 < ξ) {x : ℝ} (hx : x ≤ 1) :
    Tower (g.deficit ξ) x :=
  fun j t ht => (model_diff ξ j t).sub (g.tower ξ hξ j t ⟨ht.1,ht.2.trans hx⟩)

lemma deficit_zero (g : Exponentials) {ξ : ℝ} (hξ : 0 < ξ) (i : ℕ) :
    g.deficit ξ i 0 ≤ 0 := by
  simpa [deficit,model] using sub_nonpos.mpr (g.positive ξ hξ i)

lemma attained_below (w : Weight) {t : ℝ} {n : ℕ} (ht : 0 < t) (h : t ≤ w.u n) :
    ∃ p ≤ n, exp (w.omegaFn t) * w.M p = t^p := by
  obtain ⟨p,hp,he⟩ := lp_prefix w.positive w.mono ht n
  change _ = (p:ℝ)*log t - log (w.M p) at he
  refine ⟨p,hp,?_⟩
  rw [Weight.omegaFn, ← (w.lp_summable ht).sum_add_tsum_nat_add n, he]
  rw [show (fun i => lp (t/w.u (i+n))) = (fun _ : ℕ => (0:ℝ)) from
    funext (fun i => lp_small (div_pos ht (w.positive _))
      ((div_le_one (w.positive _)).mpr (h.trans (w.mono (Nat.le_add_left n i)))))]
  rw [tsum_zero,add_zero,exp_sub,exp_nat_mul,exp_log ht,
    exp_log (w.M_pos p),div_mul_cancel₀ _ (w.M_pos p).ne']

end Exponentials

end ProbeExponential

section Barrier

open Real
namespace Exponentials

variable {g : Exponentials} {w : Weight} {d c b a B H : ℝ}

lemma deficit_bound (hg : g.estimate w d c B) (hd : d ≤ c)
    {t x : ℝ} (ht : 0 < t) (hx : x ≤ 1)
    (he : excess w t ≤ H) (hx' : d*t*x ≤ H) :
    Bounds w (g.deficit (d*t)) x ((B+1)*exp H*exp (w.omegaFn t)) c := by
  obtain ⟨hp,hc,hB,h⟩ := hg
  intro j y hy
  apply (abs_sub _ _).trans
  have hm := w.M_pos j
  have hl : |model (d*t) j y| ≤ exp H*exp (w.omegaFn t)*c^j*w.M j := by
    rw [model,abs_of_pos (by positivity),mul_pow]
    have hu := (mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ d*t)).trans hx'
    apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hp.le hd j) (exp_omega w ht j)
      (by positivity) (by positivity)) (exp_le_exp.mpr hu) (exp_pos _).le
        (by positivity)).trans_eq
    ring
  have hr := h (d*t) (mul_pos hp ht) j y ⟨hy.1,hy.2.trans hx⟩
  rw [mul_div_cancel_left₀ _ hp.ne'] at hr
  have hk : exp (w.K t) ≤ exp H*exp (w.omegaFn t) := by
    rw [← exp_add,exp_le_exp]
    exact sub_le_iff_le_add.mp he
  apply (add_le_add hl hr).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hB.le)
      (pow_pos hc j).le) hm.le)).trans_eq
  ring

theorem propagation (hg : g.estimate w d c B) (hd : d ≤ c)
    {t x : ℝ} {q p : ℕ} (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1)
    (he : excess w t ≤ H) (hx' : d*t*x ≤ H) (hr : 4*c*x < w.R q)
    (hp : exp (w.omegaFn t)*w.M p = t^p) :
    exp (d*t*x) ≤ g.F (d*t) p x / (d*t)^p +
      (B+1)*exp H*(2*c/d)^p*(1/2:ℝ)^q := by
  have hb := deficit_bound hg hd ht hx.2 he hx'
  obtain ⟨hdp,hc,hB,_⟩ := hg
  have hf := w.upper_decay (by positivity) hc
    (g.deficit_tower (mul_pos hdp ht) hx.2) hb (g.deficit_zero (mul_pos hdp ht)) hx.1 hr p
  rw [deficit,model] at hf
  apply (mul_le_mul_iff_right₀ (pow_pos (mul_pos hdp ht) p)).mp
  rw [mul_add,mul_div_cancel₀ _ (by positivity),add_comm,← sub_le_iff_le_add]
  apply hf.trans_eq
  rw [show ∀ u v y z s : ℝ, u*v*y/z*s*w.M p = u*y/z*s*(v*w.M p) by intros;ring,hp,
    div_pow,div_pow,mul_pow,mul_pow,one_pow]
  field_simp

theorem upper (hg : g.estimate w b a B) {t d x : ℝ} {p : ℕ}
    (ht : 0 < t) (hd : 0 < d) (hdb : d ≤ b) (hx : x ∈ Icc (0:ℝ) 1)
    (he : excess w (d*t/b) ≤ H) (hp : exp (w.omegaFn t)*w.M p = t^p) :
    g.F (d*t) p x / (d*t)^p ≤ B*exp H*(a/d)^p := by
  obtain ⟨hb,ha,hB,h⟩ := hg
  have hm := w.M_pos p
  have ho := w.omega_mono (v := w) (fun _ => le_rfl)
    (by positivity : 0 < d*t/b) (show d*t/b ≤ t by
      rw [div_le_iff₀ hb,mul_comm d];exact mul_le_mul_of_nonneg_left hdb ht.le)
  have hk : exp (w.K (d*t/b)) ≤ exp H*exp (w.omegaFn t) := by
    rw [← exp_add,exp_le_exp]
    exact (sub_le_iff_le_add.mp he).trans (add_le_add_right ho _)
  rw [div_le_iff₀ (by positivity)]
  apply ((le_abs_self _).trans (h _ (mul_pos hd ht) p x hx)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk hB.le) (pow_pos ha p).le) hm.le).trans_eq
  rw [mul_pow d t,← hp,div_pow]
  field_simp

end Exponentials

end Barrier

section BarrierLog

open Real
namespace Exponentials

lemma common_majorant {n p q : ℕ} {Z X D A B : ℝ}
    (hp : p ≤ n) (hq : Z/2 < (q:ℝ)+1)
    (hx : 0 ≤ X) (hD : 1 ≤ D) (ha : 0 < A) (hb : 0 < B)
    (h : exp X ≤ A*exp (n+X/4)*D^p +
      (B+1)*exp (n+Z/64)*D^p*(1/2:ℝ)^q) :
    X ≤ 2*(log (A+(B+1))+1+log D)*((n:ℝ)+1) := by
  have hdp := zero_lt_one.trans_le hD
  have hq' : exp (n+Z/64)*(1/2:ℝ)^q ≤ exp (n+X/4+1) := by
    apply (mul_le_mul_of_nonneg_left (two_decay q) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hq,hx]
  have hd := pow_le_pow_right₀ hD hp
  have hu : exp X ≤ (A+(B+1))*exp (n+X/4+1)*D^n := by
    apply h.trans
    rw [add_mul (a := A),add_mul _ _ (D^n)]
    apply add_le_add
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one)) ha.le)
        hd (by positivity) (by positivity)
    · rw [show ∀ u v r t : ℝ, u*v*r*t = u*(v*t)*r from by intros;ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq' (by positivity))
        hd (by positivity) (by positivity)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul (by positivity)
      (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow] at hu
  have h1 := log_nonneg hD
  have h2 := log_nonneg (show 1 ≤ A+(B+1) by linarith)
  nlinarith only [hu,h1,h2,Nat.cast_nonneg n (α := ℝ),
    mul_nonneg h1 (Nat.cast_nonneg n (α := ℝ)),mul_nonneg h2 (Nat.cast_nonneg n (α := ℝ))]

lemma half_remaining (w : Weight) {n q : ℕ} (h : (q:ℝ) ≤ w.u n*w.R n/2) :
    w.R n/2 ≤ w.R q := by
  have hr := w.R_pos n
  rcases le_total q n with hq|hq
  · exact (half_le_self hr.le).trans (w.R_anti.antitone hq)
  have hh := drop_le w hq
  have hj : (↑(q-n:ℕ) : ℝ)/w.u n ≤ w.R n/2 := by
    rw [div_le_iff₀ (w.positive n)]
    exact (show (↑(q-n:ℕ) : ℝ) ≤ q by exact_mod_cast Nat.sub_le q n).trans
      (h.trans_eq (by ring))
  linarith only [hh,hj]
end Exponentials

end BarrierLog

section Strong

open Real
namespace Exponentials
variable {g : Exponentials} {w : Weight} {d c b a B A : ℝ}

/-- Decrease the frequency before choosing the propagation length.
This protects the argument against an arbitrarily abrupt jump at
the end of a very long constant block of quotients. -/
theorem tail_control (hg : g.estimate w d c B) (hf : g.estimate w b a A)
    (hd : d ≤ c) (hs : 64*c ≤ b) (n : ℕ) (hR : w.R n ≤ 16*c) :
    w.u n*w.R n ≤
      (1024*c/d * (2*(log (A+(B+1))+1+log (max (a/d) (2*c/d))))) * ((n:ℝ)+1) := by
  have hu := w.positive n
  have hr := w.R_pos n
  have hp := hg.1
  have hc := hg.2.1
  have hb := hf.1
  have ha := hf.2.1
  have hB := hg.2.2.1
  have hA := hf.2.2.1
  let t := w.u n/64
  let x := w.R n/(16*c)
  let Z := w.u n*w.R n
  let X := d*t*x
  let D := max (a/d) (2*c/d)
  let q := ⌊Z/2⌋₊
  have ht : 0 < t := by unfold t; positivity
  have hz : 0 < Z := mul_pos hu hr
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨by unfold x; positivity,
    (div_le_one (by positivity)).mpr hR⟩
  have hX : 0 < X := mul_pos (by positivity) (by unfold x; positivity)
  have hD : 1 ≤ D := le_trans ((one_le_div hp).mpr (by linarith only [hd,hc] : d ≤ 2*c))
    (le_max_right _ _)
  obtain ⟨p,hpn,hpt⟩ := attained_below w ht (by unfold t; linarith only [hu] : t ≤ w.u n)
  have hl : 4*c*x < w.R q := by
    apply lt_of_lt_of_le _ (half_remaining w (Nat.floor_le (show 0 ≤ Z/2 by positivity)))
    unfold x
    field_simp
    linarith only [hr]
  have he : excess w t ≤ n+Z/64 :=
    (excess_tail w ht n).trans_eq (by unfold t Z; ring)
  have hx' : d*t*x ≤ n+Z/64 := by
    apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd ht.le) hx.1).trans
    unfold x Z t
    field_simp
    linarith only [mul_pos hu hr]
  have hw : excess w (d*t/b) ≤ n+X/4 := by
    apply (excess_tail w (by positivity) n).trans
    apply add_le_add_right
    unfold X x
    rw [div_mul_eq_mul_div]
    field_simp
    linarith only [hs]
  have h1 := propagation hg hd ht hx he hx' hl hpt
  have h2 := upper hf ht hp (by linarith only [hd,hc,hs]) hx hw hpt
  have h3 : exp X ≤ A*exp (n+X/4)*D^p + (B+1)*exp (n+Z/64)*D^p*(1/2:ℝ)^q := by
    apply h1.trans
    apply add_le_add
    · apply h2.trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (le_max_left _ _) p) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) p) (by positivity))
        (by positivity)
  have H := common_majorant hpn (Nat.lt_floor_add_one (Z/2)) hX.le hD hA hB h3
  rw [mul_assoc (1024*c/d)]
  apply le_trans _ (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 1024*c/d))
  unfold X x t
  exact le_of_eq (by field_simp; ring)
end Exponentials

end Strong

section TwoScales

open Real
namespace Exponentials

variable {g : Exponentials} {w : Weight} {d c b a B A : ℝ}

theorem two_scales (hg : g.estimate w d c B) (hf : g.estimate w b a A)
    (hd : d ≤ c) (hs : 64*c ≤ b) : Strong w := by
  let D := 1024*c/d * (2*(log (A+(B+1))+1+log (max (a/d) (2*c/d))))
  have hc := hg.2.1
  obtain ⟨N,hN⟩ := w.exists_tail (by positivity : 0 < 16*c)
  let C := max 1 (max D (w.u N*w.R 0))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro n
  rcases le_total N n with hn|hn
  · apply (tail_control hg hf hd hs n ((w.R_anti.antitone hn).trans hN.le)).trans
    exact mul_le_mul_of_nonneg_right ((le_max_left D _).trans (le_max_right _ _))
      (by positivity)
  apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hC)
    (by simp : (1:ℝ) ≤ n+1))
  apply le_trans _ ((le_max_right D (w.u N*w.R 0)).trans (le_max_right _ _))
  exact mul_le_mul (w.mono hn) (w.R_anti.antitone (Nat.zero_le n))
    (w.R_pos n).le (w.positive _).le

theorem forward.strong (h : g.forward w) : Strong w := by
  obtain ⟨c,B,hg⟩ := h 1 zero_lt_one
  have hc := hg.2.1
  obtain ⟨a,A,hf⟩ := h (64*c) (by positivity)
  exact two_scales (hg.shrink (lt_min zero_lt_one hc) (min_le_left _ _)) hf
    (min_le_right _ _) le_rfl

theorem backward.strong (h : g.backward w) : Strong w := by
  obtain ⟨b,A,hf⟩ := h 1 zero_lt_one
  have hb := hf.1
  have hc : 0 < b/64 := by positivity
  obtain ⟨d,B,hg⟩ := h _ hc
  exact two_scales (hg.shrink (lt_min hg.1 hc) (min_le_left _ _)) hf
    (min_le_right _ _) (by linarith)

end Exponentials

end TwoScales

end MixedWhitney.Linear
