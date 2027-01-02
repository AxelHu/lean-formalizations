import LWColumnTests
import Mathlib.Data.Real.Sqrt
import WHCost

/-!
Choice of radii and convolution lengths. The square-root taper handles all
small target steps at once.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Radii

/-- A sequence of radii that works at every scale. No monotonicity of
these radii is postulated. -/
structure Radii (w : Weight) (P : ℕ → ℝ) (A : ℝ) (r : ℕ → ℝ) : Prop where
  base : 1 ≤ A
  pos : ∀ n : ℕ, 0 < n → 0 < r n
  start : ∀ n : ℕ, 0 < n → (n:ℝ)/w.u (n-1) ≤ r n
  fits : ∀ n : ℕ, 0 < n → ∀ i ≤ n,
    P n * r n^(n-i) ≤ A^n * w.M i * (n:ℝ)^(n-i)
  tail : ∀ u : ℝ, 0 < u → ∃ K : ℕ, 1 ≤ K ∧
    ∀ n : ℕ, 0 < n → u*w.R (K*n) ≤ r n

def allowed (w : Weight) (P : ℕ → ℝ) (A : ℝ) (n : ℕ) :=
  {x : ℝ | ∀ i ≤ n, P n * x^(n-i) ≤ A^n * w.M i * (n:ℝ)^(n-i)}

variable {P : ℕ → ℝ} {w : Weight} {A : ℝ} {n : ℕ}

lemma allowed_closed : IsClosed (allowed w P A n) := by
  rw [allowed, Set.setOf_forall]
  apply isClosed_iInter
  intro i
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro _
  exact isClosed_le (continuous_const.mul (continuous_pow _)) continuous_const

lemma allowed_bounded (hn : 0 < n) (hp : 0 < P n) :
    BddAbove (allowed w P A n) := by
  refine ⟨max 1 (A^n * w.M 0 * (n:ℝ)^n / P n),?_⟩
  intro x hx
  rcases le_total x 1 with h|h
  · exact h.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ hp,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h hn.ne') hp.le).trans (hx 0 (by omega))

lemma allowed_lower (ha : 1 ≤ A) (hm : P n ≤ A^n*w.M n) :
    (n:ℝ)/w.u (n-1) ∈ allowed w P A n := by
  intro i hi
  have hu := w.positive (n-1)
  have hp := zero_lt_one.trans_le ha
  apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (block_upper w hi (le_refl _)) (by positivity : 0 ≤ A^n))
    (by positivity : 0 ≤ ((n:ℝ)/w.u (n-1))^(n-i))).trans_eq
  rw [div_pow]
  field_simp

theorem B.radii (hp : ∀ n, 0 < n → 0 < P n) (hb : B P w) :
    ∃ A r, Radii w P A r := by
  obtain ⟨a,ha,h⟩ := hb
  have hfirst (n : ℕ) (hn : 0 < n) : (n:ℝ)/w.u (n-1) ∈ allowed w P a n := by
    obtain ⟨k,_,hk⟩ := h 1 zero_lt_one
    exact allowed_lower ha (by simpa using hk n hn n le_rfl)
  refine ⟨a,fun j => sSup (allowed w P a j),ha,?_,?_,?_,?_⟩
  · intro m hm
    exact (div_pos (by positivity) (w.positive _)).trans_le
      (le_csSup (allowed_bounded hm (hp m hm)) (hfirst m hm))
  · intro m hm
    exact le_csSup (allowed_bounded hm (hp m hm)) (hfirst m hm)
  · intro m hm
    exact allowed_closed.csSup_mem ⟨_,hfirst m hm⟩ (allowed_bounded hm (hp m hm))
  · intro u hu
    obtain ⟨k,hk,hku⟩ := h u hu
    exact ⟨k,hk,fun m hm => le_csSup (allowed_bounded hm (hp m hm)) (hku m hm)⟩

end Radii

section Price

variable (w : Weight)

/-- Derivative cost at a prescribed positive level. -/
def price (z : ℝ) (k : ℕ) := ∏ i ∈ range k, max (w.u i) z

lemma price_succ (z : ℝ) (k : ℕ) :
    price w z (k+1) = price w z k * max (w.u k) z := prod_range_succ _ _

lemma price_pos (z : ℝ) (k : ℕ) : 0 < price w z k :=
  prod_pos fun _ _ => lt_of_lt_of_le (w.positive _) (le_max_left _ _)

lemma price_shift {z : ℝ} (hz : 0 < z) {l j : ℕ} (hl : l ≤ j) :
    z^l * price w z (j-l) ≤ price w z j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_sub_cancel_left, mul_comm, Nat.add_comm l k]
  unfold price
  rw [prod_range_add]
  apply mul_le_mul_of_nonneg_left _ (price_pos w z k).le
  rw [show z^l = ∏ _i ∈ range l, z by rw [prod_const,card_range]]
  exact prod_le_prod (fun _ _ => hz.le) fun _ _ => le_max_right _ _

lemma price_fixed {z Q A H : ℝ} (ha : 0 < A) (hh : 1 ≤ H)
    (hf : ∀ j : ℕ, Q*z^j ≤ A*H^j*w.M j) (j : ℕ) :
    Q*price w z j ≤ A*H^j*w.M j := by
  induction j with
  | zero => simpa [price] using hf 0
  | succ j ih =>
    have hp := zero_lt_one.trans_le hh
    have hm := w.M_pos j
    rcases le_total z (w.u j) with hu|hu
    · rw [price_succ, max_eq_left hu, ← mul_assoc, Weight.M_succ]
      apply (mul_le_mul_of_nonneg_right ih (w.positive _).le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (Nat.le_succ j)) ha.le)
        hm.le) (w.positive _).le
    have he : price w z (j+1) = z^(j+1) := by
      unfold price
      calc
        _ = ∏ _i ∈ range (j+1), z :=
          prod_congr rfl fun i hi => max_eq_right
            ((w.mono (Nat.le_of_lt_succ (mem_range.mp hi))).trans hu)
        _ = _ := by rw [prod_const,card_range]
    rw [he]
    exact hf _

lemma from_radius {n i : ℕ} (hi : i ≤ n) (hn : 0 < n)
    {a A r : ℝ} (hr : 0 < r) (hf : a*r^(n-i) ≤ A*w.M i*(n:ℝ)^(n-i)) :
    a / ((n:ℝ)/r)^n * ((n:ℝ)/r)^i ≤ A*w.M i := by
  let z := (n:ℝ)/r
  have hz : 0 < z := by unfold z;positivity
  change a / z^n * z^i ≤ _
  have ha : a ≤ A*w.M i*z^(n-i) := by
    unfold z
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact hf
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right ha (pow_pos hz _).le).trans_eq
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi]

end Price

section TailSize

variable {P : ℕ → ℝ} {w : Weight} {A : ℝ} {r : ℕ → ℝ}
namespace Radii

lemma radius_floor (h : Radii w P A r) {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : n-1 ≤ i) :
    (n:ℝ) / r n ≤ w.u i := by
  have h1 := (div_le_iff₀ (w.positive _)).mp (h.start n hn)
  rw [div_le_iff₀ (h.pos n hn)]
  exact h1.trans ((mul_le_mul_of_nonneg_left (w.mono hi) (h.pos n hn).le).trans_eq (mul_comm _ _))

lemma uniform_tail (h : Radii w P A r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → w.R n ≤ C*r n := by
  obtain ⟨K,hK,hk⟩ := h.tail 1 zero_lt_one
  refine ⟨K+1,by simp,?_⟩
  intro n hn
  have hd := drop_le w (show n ≤ K*n from Nat.le_mul_of_pos_left n hK)
  have hs : w.R (K*n) ≤ r n := by simpa using hk n hn
  have hc : ((K*n-n:ℕ):ℝ) / w.u n ≤ (K:ℝ)*r n := by
    have htop : ((K*n-n:ℕ):ℝ) ≤ (K:ℝ)*n := by exact_mod_cast Nat.sub_le _ _
    apply (div_le_div_of_nonneg_right htop (w.positive n).le).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (w.positive _)
        (w.mono (Nat.sub_le n 1))).trans (h.start _ hn)) (Nat.cast_nonneg _)
  rw [add_mul,one_mul]
  exact hd.trans (add_le_add hc hs)

lemma late (h : Radii w P A r) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ i ≥ K*n, 2*Real.sqrt (w.R i/r n) ≤ ε := by
  obtain ⟨K,hK,hk⟩ := h.tail (4/ε^2) (by positivity)
  refine ⟨K,hK,?_⟩
  intro n hn i hi
  have hs := (mul_le_mul_of_nonneg_left (w.R_anti.antitone hi)
    (by positivity : 0 ≤ 4/ε^2)).trans (hk n hn)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hs
  have hl : Real.sqrt (w.R i/r n) ≤ ε/2 := by
    rw [Real.sqrt_le_iff,div_le_iff₀ (h.pos n hn)]
    exact ⟨by positivity, by linarith only [hs]⟩
  linarith

end Radii

end TailSize

section Taper

open Real

variable (w : Weight)

/-- Lengths fixed before the derivative scale is requested. Indices i < n
correspond to the first n uniform lengths. -/
def width (r : ℝ) (n i : ℕ) : ℝ :=
  if i < n then r/n else r*(√(w.R i/r) - √(w.R (i+1)/r))

theorem telescoping {r : ℝ} (hr : 0 < r) {n i : ℕ} (hi : n ≤ i) :
    width w r n i * ((√(w.R i/r)+√(w.R (i+1)/r))*w.u i) = 1 := by
  have h1 := (div_pos (w.R_pos i) hr).le
  have h2 := (div_pos (w.R_pos (i+1)) hr).le
  have hu := w.positive i
  rw [width,if_neg (not_lt.mpr hi)]
  calc
    _ = r*((√(w.R i/r))^2 - (√(w.R (i+1)/r))^2)*w.u i := by ring
    _ = _ := by rw [sq_sqrt h1,sq_sqrt h2,w.R_decomp i];field_simp;ring

lemma width_pos {r : ℝ} (hr : 0 < r) (n i : ℕ) : 0 < width w r n i := by
  rcases lt_or_ge i n with h|h
  · rw [width, if_pos h]
    have : 0 < n := by omega
    positivity
  have ht := telescoping w hr h
  have hv := sqrt_pos_of_pos (div_pos (w.R_pos i) hr)
  have hu := w.positive i
  have hy : 0 < (√(w.R i/r)+√(w.R (i+1)/r))*w.u i := by positivity
  exact pos_of_mul_pos_left (ht.symm ▸ zero_lt_one : 0 < width w r n i *
    ((√(w.R i/r)+√(w.R (i+1)/r))*w.u i)) hy.le

theorem width_sum {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    Summable (width w r n) ∧ (∑' i, width w r n i) ≤ (1+√(w.R n/r))*r := by
  let f := width w r n
  have hpos (i : ℕ) : 0 ≤ f i := (width_pos w hr n i).le
  have he (l : ℕ) : ∑ i ∈ range (n+l), f i =
      (1+√(w.R n/r))*r - r*√(w.R (n+l)/r) := by
    induction l with
    | zero =>
      have h0 (i : ℕ) (hi : i ∈ range n) : f i = r/n := if_pos (mem_range.mp hi)
      rw [Nat.add_zero,sum_congr rfl h0, sum_const,card_range,nsmul_eq_mul,
        mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]
      ring
    | succ l ih =>
      rw [← Nat.add_assoc,sum_range_succ,ih, show f (n+l) =
        r*(√(w.R (n+l)/r) - √(w.R (n+l+1)/r)) by
          unfold f width;rw [if_neg (by omega)]]
      ring
  have hub (l : ℕ) : ∑ i ∈ range l, f i ≤ (1+√(w.R n/r))*r := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left l n))
      (fun i _ _ => hpos i))
    rw [he]
    exact sub_le_self _ (by positivity)
  have hm := summable_of_sum_range_le hpos hub
  exact ⟨hm,hm.tsum_le_of_sum_range_le hub⟩

theorem inverse_width {n i : ℕ} {r : ℝ} (hr : 0 < r) (hi : n ≤ i) :
    1 / width w r n i ≤ 2 * √(w.R i/r) * w.u i := by
  have hu := w.positive i
  rw [div_le_iff₀ (width_pos w hr n i),mul_comm _ (width w r n i)]
  apply (telescoping w hr hi).symm.le.trans
  apply mul_le_mul_of_nonneg_left _ (width_pos w hr n i).le
  apply mul_le_mul_of_nonneg_right _ hu.le
  have h := sqrt_le_sqrt (div_le_div_of_nonneg_right (w.R_anti.antitone (Nat.le_succ i)) hr.le)
  linarith

end Taper

section Fixed

open Real
variable {w : Weight} {P r : ℕ → ℝ} {A : ℝ}

theorem Radii.price (h : Radii w P A r) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    P n / ((n:ℝ)/r n)^n * Linear.price w ((n:ℝ)/r n) j ≤ A^n * w.M j := by
  let z := (n:ℝ)/r n
  have hm (i : ℕ) (hi : i ≤ n) :
      P n / z^n * z^i ≤ A^n * w.M i :=
    from_radius w hi hn (h.pos _ hn) (h.fits n hn i hi)
  have hp := zero_lt_one.trans_le h.base
  suffices hfix : ∀ i : ℕ, P n / z^n * z^i ≤ A^n * (1:ℝ)^i * w.M i by
    simpa only [one_pow,mul_one,z] using price_fixed w (pow_pos hp n) le_rfl hfix j
  intro i
  rw [one_pow,mul_one]
  rcases le_total i n with hi|hi
  · exact hm i hi
  induction i, hi using Nat.le_induction with
  | base => exact hm n le_rfl
  | succ i hi ih =>
    have hr := h.pos _ hn
    have hm' := w.M_pos i
    rw [pow_succ,← mul_assoc,Weight.M_succ,← mul_assoc]
    exact mul_le_mul ih (h.radius_floor hn (by omega))
      (by unfold z; positivity) (by positivity)

theorem order_contact (w : Weight) {n : ℕ} (hn : 0 < n) :
    w.order (w.R (n-1)) = n := by
  have h := w.R_pos (n-1)
  have hh := w.order_lt h
  have hl := w.R_anti.lt_iff_gt.mp hh
  by_contra he
  have ht := w.order_min h (show n < w.order (w.R (n-1)) by omega)
  exact (w.R_anti (show n-1 < n by omega)).not_ge ht

lemma suffix_at {n a : ℕ} (hn : 0 < n) :
    w.M n * w.level n^a ≤ exp (n:ℝ) * w.M (n+a) := by
  have hr := w.R_pos (n-1)
  have h := w.suffix_product hr a
  rw [order_contact w hn] at h
  have hm := w.M_pos n
  have hx := Real.pow_div_factorial_le_exp (n:ℝ) (by positivity) a
  have hh := mul_le_mul hx h (by positivity) (exp_pos _).le
  apply (mul_le_mul_iff_left₀ (pow_pos hr a)).mp
  rw [Weight.level, div_pow]
  convert hh using 1
  · field_simp
  · ring

theorem R.price {b H C : ℝ} (hH : 1 ≤ H) (hC : 0 < C)
    {n : ℕ} (hn : 0 < n)
    (h : ∀ i ≤ n, b^n*P n ≤ C * H^i * w.M i * w.level n^(n-i)) (j : ℕ) :
    b^n*P n / w.level n^n * Linear.price w (w.level n) j ≤
      (C*exp (n:ℝ)) * H^j * w.M j := by
  have hp := zero_lt_one.trans_le hH
  have hl := w.level_pos hn
  apply price_fixed w (by positivity) hH _ j
  intro k
  have hm := w.M_pos k
  rcases le_total k n with hk|hk
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right (h k hk) (pow_pos hl k).le).trans
    rw [mul_assoc (C*H^k*w.M k),← pow_add,Nat.sub_add_cancel hk]
    have he := one_le_exp (Nat.cast_nonneg n)
    gcongr
    exact le_mul_of_one_le_right hC.le he
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  have ho := h n le_rfl
  rw [Nat.sub_self, pow_zero,mul_one] at ho
  rw [pow_add,← mul_assoc]
  have hc : b^n*P n / w.level n^n * w.level n^n ≤ C*H^n*w.M n := by
    rw [div_mul_cancel₀ _ (pow_pos hl _).ne']
    exact ho
  calc
    _ ≤ C*H^n*w.M n * w.level n^a :=
      mul_le_mul_of_nonneg_right hc (pow_pos hl _).le
    _ = C*H^n*(w.M n * w.level n^a) := by ring
    _ ≤ C*H^(n+a)*(exp (n:ℝ)*w.M (n+a)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) hC.le)
        (suffix_at hn) (mul_nonneg (w.M_pos n).le (pow_pos hl _).le) (by positivity)
    _ = _ := by ring

end Fixed

section BWidths

open Real

variable {w : Weight} {P r : ℕ → ℝ} {A : ℝ}
namespace Radii

lemma all_widths (h : Radii w P A r) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      (∀ i, 0 < width w (r n) n i) ∧ Summable (width w (r n) n) ∧
      (∑' i, width w (r n) n i) ≤ D*r n := by
  obtain ⟨C,hc,hc'⟩ := h.uniform_tail
  refine ⟨1+√C,by positivity,?_⟩
  intro n hn
  have hp := h.pos n hn
  obtain ⟨h1,h2⟩ := width_sum w hn hp
  exact ⟨width_pos w hp n, h1,h2.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (sqrt_le_sqrt ((div_le_iff₀ hp).mpr (hc' n hn))) _) hp.le)⟩

lemma split_cost (h : Radii w P A r) {ε : ℝ} (he : 0 < ε) :
    ∃ (K : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ,
      1 / width w (r n) n i ≤
        (if i < K*n then C else 1) * ε * max (w.u i) ((n:ℝ)/r n) := by
  obtain ⟨D,hd,hd'⟩ := h.uniform_tail
  obtain ⟨K,hK,hk⟩ := h.late he
  let C := max 1 (max 1 (2*√D)/ε)
  have hs : max 1 (2*√D) ≤ C*ε := (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨K,C,le_max_left _ _,?_⟩
  intro n hn i
  have hr := h.pos _ hn
  have hu := w.positive i
  have hm : 0 < max (w.u i) ((n:ℝ)/r n) := hu.trans_le (le_max_left _ _)
  split
  · rcases lt_or_ge i n with hi|hi
    · rw [width, if_pos hi, one_div, inv_div]
      exact (le_max_right _ _).trans (le_mul_of_one_le_left hm.le
        ((le_max_left _ _).trans hs))
    · apply (inverse_width w hr hi).trans
      apply mul_le_mul _ (le_max_left _ _) hu.le (zero_le_one.trans ((le_max_left _ _).trans hs))
      apply le_trans _ ((le_max_right _ _).trans hs)
      exact mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt ((div_le_iff₀ hr).mpr ((w.R_anti.antitone hi).trans (hd' n hn))))
        (by norm_num)
  · rename_i hi
    have hi' := le_of_not_gt hi
    apply (inverse_width w hr ((Nat.le_mul_of_pos_left n hK).trans hi')).trans
    rw [one_mul]
    exact mul_le_mul (hk n hn i hi') (le_max_left _ _) hu.le he.le

theorem costs (h : Radii w P A r) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ j : ℕ,
      (∏ i ∈ range j, 1 / width w (r n) n i) ≤
        D^n * ε^j * Linear.price w ((n:ℝ)/r n) j := by
  obtain ⟨K,C,hC,hp⟩ := h.split_cost he
  refine ⟨C^K,one_le_pow₀ hC,?_⟩
  intro n hn j
  have hr := h.pos _ hn
  apply (prod_le_prod (s := range j) (fun i _ => (one_div_pos.mpr
    (width_pos w hr n i)).le) (fun i _ => hp n hn i)).trans
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range,← pow_mul]
  apply mul_le_mul_of_nonneg_right _ (price_pos w ((n:ℝ)/r n) j).le
  apply mul_le_mul_of_nonneg_right _ (pow_pos he j).le
  have H (m : ℕ) : (∏ i ∈ range m, if i < K*n then C else 1) =
      C^(min m (K*n)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ,ih]
      split
      · rename_i hi
        rw [min_eq_left hi.le,min_eq_left hi,pow_succ]
      · rename_i hi
        rw [min_eq_right (le_of_not_gt hi),min_eq_right (by omega),mul_one]
  rw [H]
  exact pow_le_pow_right₀ hC (min_le_right _ _)

end Radii

end BWidths

end MixedWhitney.Linear
