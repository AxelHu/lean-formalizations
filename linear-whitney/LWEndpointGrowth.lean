import LWTailObstruction

/-!
The Beurling criterion from the strong tail condition, and uniform growth on a
short interval in the Roumieu test.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section StrongB

namespace Strong

variable {w : Weight} {C : ℝ}

/-- The strong nonquasianalytic condition, with the paper's indexing. -/
lemma at_index (hc : ∀ n : ℕ, w.u n * w.R n ≤ C*((n:ℝ)+1)) {n : ℕ} (hn : 0 < n) :
    w.u (n-1)*w.R (n-1) ≤ C*(n:ℝ) := by
  have h := hc (n-1)
  rw [← Nat.cast_add_one,Nat.sub_add_cancel hn] at h
  exact h

lemma doubling (hp : 0 < C) (hc : ∀ n : ℕ, w.u n * w.R n ≤ C*((n:ℝ)+1))
    {n : ℕ} (hn : 0 < n) :
    w.R (2*n-1) ≤ 2*C*(w.R (n-1)-w.R (2*n-1)) := by
  have ht := (w.tail_summable (n-1)).sum_add_tsum_nat_add n
  have he : (∑' i, 1 / w.u (i+n+(n-1))) = w.R (2*n-1) := by
    refine tsum_congr fun i => ?_
    rw [show i+n+(n-1) = i+(2*n-1) by omega]
  rw [he] at ht
  have hsum : (n:ℝ)/w.u (2*n-1) ≤ w.R (n-1)-w.R (2*n-1) := by
    rw [sub_eq_iff_eq_add.mpr (show w.R (n-1) =
        (∑ i ∈ range n, 1/w.u (i+(n-1)))+w.R (2*n-1) from ht.symm)]
    rw [show (n:ℝ)/w.u (2*n-1) = ∑ _i ∈ range n, 1/w.u (2*n-1) by
      rw [sum_const,card_range,nsmul_eq_mul];ring]
    exact sum_le_sum fun i hi => one_div_le_one_div_of_le (w.positive _)
      (w.mono (by have := mem_range.mp hi;omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (w.positive _),mul_comm]
  apply (at_index hc (by omega : 0 < 2*n)).trans_eq
  push_cast
  ring

lemma dyadic (hp : 0 < C) (hc : ∀ n : ℕ, w.u n * w.R n ≤ C*((n:ℝ)+1))
    {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (j:ℝ)*w.R (2^j*n-1) ≤ 2*C*(w.R (n-1)-w.R (2^j*n-1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := doubling hp hc (by positivity : 0 < 2^j*n)
    have hle := w.R_anti.antitone (Nat.sub_le_sub_right
      (show 2^j*n ≤ 2*(2^j*n) by omega) 1)
    rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul]
    linarith only [ih,h,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg j (α := ℝ))]

theorem criterion (hs : Strong w) : B w.M w := by
  obtain ⟨C,hC,hc⟩ := hs
  have hp := zero_lt_one.trans_le hC
  refine ⟨1,le_rfl,?_⟩
  intro u hu
  obtain ⟨j,hj⟩ := exists_nat_gt (u*2*C*C)
  refine ⟨2^j,by exact Nat.one_le_pow j 2 (by norm_num),?_⟩
  intro n hn i hi
  have ht : (j:ℝ) * w.R (2^j*n) ≤ 2*C*w.R (n-1) :=
    (mul_le_mul_of_nonneg_left (w.R_anti.antitone (Nat.sub_le _ _)) (Nat.cast_nonneg _)).trans
      ((dyadic hp hc hn j).trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (w.R_pos _).le) (by positivity)))
  have hb : w.u (n-1) * (u*w.R (2^j*n)) ≤ (n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left ht (w.positive (n-1)).le
    have hx := mul_le_mul_of_nonneg_right hj.le (mul_pos (w.positive (n-1)) (w.R_pos (2^j*n))).le
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*C*C)).mp
    linarith only [hh,hx,mul_le_mul_of_nonneg_left (at_index hc hn) (by positivity : 0 ≤ 2*C)]
  have hr := w.R_pos (2^j*n)
  have hm := w.M_pos i
  rw [one_pow,one_mul]
  apply (mul_le_mul_of_nonneg_right (block_upper w hi le_rfl)
    (by positivity : 0 ≤ (u*w.R (2^j*n))^(n-i))).trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos (w.positive _) (by positivity)).le hb _) hm.le

end Strong

end StrongB

section Endpoint

open Real
namespace Exponentials

/-- At the nth quotient, k=n is a contact even when the quotient
occurs repeatedly. -/
lemma nth_contact (w : Weight) {n : ℕ} (hn : 0 < n) :
    w.omegaFn (w.u (n-1)) = n*log (w.u (n-1))-log (w.M n) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk,Nat.succ_sub_one,omega_contact,Weight.M_succ,
    log_mul (w.M_pos _).ne' (w.positive _).ne',Nat.cast_succ]
  ring

lemma contact_power (w : Weight) {n : ℕ} (hn : 0 < n) :
    exp (w.omegaFn (w.u (n-1)))*w.M n = w.u (n-1)^n := by
  rw [nth_contact w hn,exp_sub,exp_nat_mul,exp_log (w.positive _),exp_log (w.M_pos _),
    div_mul_cancel₀ _ (w.M_pos _).ne']

lemma contact_range (w : Weight) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/w.u (n-1) ≤ w.R 0 := by
  have h := w.R_count 0 (n-1)
  rwa [Nat.zero_add,← Nat.cast_add_one,Nat.sub_add_cancel hn] at h

lemma at_top {g : Exponentials} {w : Weight} {a B C : ℝ}
    (hs : g.estimate w 1 a B)
    (hc : ∀ n : ℕ, w.u n * w.R n ≤ C*((n:ℝ)+1))
    {n : ℕ} (hn : 0 < n) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |g.F (w.u (n-1)) n x| ≤
      B*(exp (1+C)*a)^n * w.u (n-1)^n := by
  let t := w.u (n-1)
  obtain ⟨_,ha,hB,h⟩ := hs
  have ht : 0 < t := w.positive _
  have he := excess_tail w ht (n-1)
  have hu : (↑(n-1:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hk : w.K t ≤ n*(1+C)+w.omegaFn t := by
    have h1 : t*w.R (n-1) ≤ C*n := Strong.at_index hc hn
    unfold excess at he
    linarith only [hu,h1,he]
  have hm := w.M_pos n
  have h' := h t ht n x hx
  rw [div_one] at h'
  apply h'.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hk) hB.le) (pow_pos ha n).le) hm.le).trans_eq
  rw [exp_add,exp_nat_mul,mul_pow,← contact_power w hn]
  unfold t
  ring

lemma sign_taylor {g : Exponentials} {t x B : ℝ} {n j : ℕ}
    (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1)
    (hb : ∀ y ∈ Icc 0 x, g.deficit t n y ≤ B) (hj : j ≤ n) :
    g.deficit t j x ≤ B*mon x (n-j) := by
  let f := fun i y => g.deficit t i y - spike n B i y
  have hh : Tower f x := fun i y hy =>
    (g.deficit_tower ht hx.2 i y hy).sub (spike_tower n B x i y hy)
  have hz (i : ℕ) (hi : i < n) : f i 0 ≤ 0 := by
    simpa [f,spike_zero,hi.ne] using g.deficit_zero ht i
  have he (y : ℝ) (hy : y ∈ Icc 0 x) : f n y ≤ 0 := by
    simpa [f,spike,mon] using sub_nonpos.mpr (hb y hy)
  have h := tower_order hh hz he j hj x (right_mem_Icc.mpr hx.1)
  simpa [f,spike,hj] using sub_nonpos.mp h

end Exponentials

end Endpoint

section Reach

open Real
namespace Exponentials

variable {g : Exponentials} {w : Weight} {H δ : ℝ}

/-- A single scale supplies the terminal bound for Taylor's formula
at *all* quotient contacts. -/
lemma terminal (hg : g.forward w) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, 0 < n → ∀ y ∈ Icc (0:ℝ) 1,
      w.u (n-1)*y ≤ n →
      g.deficit (w.u (n-1)) n y ≤ H^n * w.u (n-1)^n := by
  obtain ⟨a,B,hs⟩ := hg 1 zero_lt_one
  obtain ⟨C,_,hc⟩ := hg.strong
  let M := max (exp 1) (exp (1+C)*a)
  have hM : 1 ≤ M := (one_le_exp zero_le_one).trans (le_max_left _ _)
  have hp := zero_lt_one.trans_le hM
  have hB := hs.2.2.1
  have ha := hs.2.1
  have hb : 1 ≤ 1+B := le_add_of_nonneg_right hB.le
  refine ⟨(1+B)*M,one_le_mul_of_one_le_of_one_le hb hM,?_⟩
  intro n hn y hy ht
  let t := w.u (n-1)
  have htp : 0 < t := w.positive _
  have he : exp (t*y) ≤ M^n := by
    apply (exp_le_exp.mpr ht).trans
    rw [show (n:ℝ) = n*1 by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (le_max_left _ _) n
  have hf : -g.F t n y ≤ B*M^n*t^n := by
    apply ((neg_le_abs _).trans (at_top hs hc hn y hy)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n) hB.le) (pow_pos htp n).le
  rw [deficit,model,sub_eq_add_neg,mul_pow (1+B)]
  apply (add_le_add (mul_le_mul_of_nonneg_left he (pow_pos htp n).le) hf).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hb hn.ne') (pow_pos hp n).le) (pow_pos htp n).le)
  exact le_of_eq (by ring)

lemma small_remainder (hH : 1 ≤ H) (hδ : 0 < δ)
    (hs : δ ≤ 1/(2*H*exp 1)^2) {n j : ℕ} (hn : 0 < n) (hj : 2*j ≤ n) :
    H^n * mon (δ*n) (n-j) ≤ 1/2 := by
  have hp := zero_lt_one.trans_le hH
  have hh : 1 ≤ 2*H*exp 1 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hH) (one_le_exp zero_le_one)
  have hd : δ^(n-j) ≤ (1/(2*H*exp 1))^n := by
    apply (pow_le_pow_left₀ hδ.le hs (n-j)).trans
    rw [show 1/(2*H*exp 1)^2 = (1/(2*H*exp 1))^2 by rw [div_pow,one_pow],← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr hh) (by omega)
  have he : (n:ℝ)^(n-j)/(n-j).factorial ≤ exp 1^n := by
    rw [← exp_nat_mul,mul_one]
    exact pow_div_factorial_le_exp _ (by positivity) _
  rw [mon,mul_pow,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hd he (by positivity) (by positivity))
    (pow_pos hp n).le).trans
  rw [← mul_pow,← mul_pow,show H*(1/(2*H*exp 1)*exp 1) = 1/2 by field_simp]
  simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show 1 ≤ n from hn)

end Exponentials

end Reach

section LeftHalf

open Real
namespace Exponentials

variable {g : Exponentials} {w : Weight}

def Reach (g : Exponentials) (w : Weight) (δ : ℝ) :=
  0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ j : ℕ, 2*j ≤ n →
    ∃ x ∈ Icc (0:ℝ) 1, exp (δ*n) * w.u (n-1)^j ≤ 2*g.F (w.u (n-1)) j x

theorem forward.reach (hg : g.forward w) : ∃ δ, g.Reach w δ := by
  obtain ⟨H,hH,h⟩ := terminal hg
  have hp := zero_lt_one.trans_le hH
  have hr := w.R_pos 0
  let δ := min (1/(2*H*exp 1)^2) (min 1 (1/w.R 0))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ' : δ ≤ 1/w.R 0 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro n hn j hj
  let t := w.u (n-1)
  have ht : 0 < t := w.positive _
  let x := δ*((n:ℝ)/t)
  have hx : x ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold x; positivity,?_⟩
    apply (mul_le_mul_of_nonneg_left (contact_range w hn) hδ.le).trans
    exact (le_div_iff₀ hr).mp hδ'
  have he : t*x = δ*n := by unfold x; field_simp
  have hb (y : ℝ) (hy : y ∈ Icc 0 x) : g.deficit t n y ≤ H^n*t^n := by
    apply h n hn y ⟨hy.1,hy.2.trans hx.2⟩
    apply (mul_le_mul_of_nonneg_left hy.2 ht.le).trans
    rw [he]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hd
  have h1 := sign_taylor ht hx hb (by omega : j ≤ n)
  have h2 := small_remainder hH hδ (by exact min_le_left _ _) hn hj
  have hm : H^n*t^n*mon x (n-j) = H^n * mon (δ*n) (n-j) * t^j := by
    rw [← he,mon,mon,mul_pow t x]
    have hi : t^n = t^(n-j)*t^j := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [hi]
    ring
  rw [hm,deficit,model,he] at h1
  refine ⟨x,hx,?_⟩
  change exp (δ*n)*t^j ≤ 2*g.F t j x
  have hu := one_le_exp (by positivity : 0 ≤ δ*n)
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (pow_pos ht j).le,
    mul_le_mul_of_nonneg_left hu (pow_pos ht j).le]

end Exponentials

end LeftHalf

end MixedWhitney.Linear
