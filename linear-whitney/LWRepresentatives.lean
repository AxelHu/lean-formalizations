import LWBoxes
import LWCutoffData

/-!
Monomials times cutoffs, with one set of representatives for each order of
estimates.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Column

open scoped ContDiff
open Real

/-- Coordinate functions for a jet right inverse. -/
structure Cardinal (n : ℕ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  origin : ∀ j, iteratedDeriv j g 0 = if j = n then 1 else 0

lemma cardinal_constant : Cardinal 0 (fun _ => 1) := ⟨contDiff_const,fun _ => iteratedDeriv_const⟩

lemma spike_all (n : ℕ) (a : ℝ) :
    ContDiff ℝ ∞ (spike n a 0) ∧ ∀ j, iteratedDeriv j (spike n a 0) = spike n a j := by
  apply rows_smooth
  intro j t
  change HasDerivAt (fun x => spike n a j x) _ t
  rcases lt_trichotomy j n with hj|hj|hj
  · let m := n-(j+1)
    simp only [spike, if_pos hj.le, if_pos (show j+1 ≤ n from hj), mon]
    rw [show n-j = m+1 by unfold m; omega]
    convert ((hasDerivAt_pow (m+1) t).div_const ((m+1).factorial : ℝ)).const_mul a using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    change a * (t^m / m.factorial) = _
    have hc : 0 < ((m+1:ℕ):ℝ) := by positivity
    field_simp
  · subst j
    simpa [spike,mon] using hasDerivAt_const t a
  · simpa [spike,not_le.mpr hj,show ¬j+1 ≤ n by omega] using hasDerivAt_const t (0:ℝ)

def column (n : ℕ) (χ : ℝ → ℝ) : ℝ → ℝ := spike n 1 0 * χ

variable {d : ℕ → ℝ} {r D : ℝ} {χ : ℝ → ℝ}

theorem Mask.cardinal (hm : Mask r D d χ) (hr : 0 < r) (n : ℕ) :
    Cardinal n (column n χ) := by
  refine ⟨(spike_all n 1).1.mul hm.smooth,?_⟩
  have he : column n χ =ᶠ[𝓝 0] spike n 1 0 := by
    have h : {x : ℝ | |x| < r/4} ∈ 𝓝 0 :=
      (isOpen_lt continuous_id.abs continuous_const).mem_nhds
        (show |(0:ℝ)| < r/4 by rw [abs_zero]; positivity)
    filter_upwards [h] with x hx
    rw [column, Pi.mul_apply,hm.plateau x (le_of_lt hx),mul_one]
  intro j
  rw [he.iteratedDeriv_eq j, (spike_all n 1).2 j, spike_zero]

theorem Mask.vanish (hm : Mask r D d χ) {x : ℝ} (hx : r < |x|) (n j : ℕ) :
    iteratedDeriv j (column n χ) x = 0 := by
  have he : column n χ =ᶠ[𝓝 x] fun _ => 0 := by
    have h : {y : ℝ | r < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_id.abs).mem_nhds hx
    filter_upwards [h] with y hy
    rw [column,Pi.mul_apply,hm.outside y (le_of_lt hy),mul_zero]
  rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
  simp

theorem spike_size {n : ℕ} {x z : ℝ} (hz : 0 < z) (hx : |x| * z ≤ n) (l : ℕ) :
    |spike n 1 l x| ≤ exp 1^n / z^n * z^l := by
  by_cases hl : l ≤ n
  · rw [spike,if_pos hl,one_mul,mon,abs_div,abs_pow,Nat.abs_cast,
      ← exp_nat_mul,mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
      show z^n = z^(n-l)*z^l by rw [← pow_add,Nat.sub_add_cancel hl],
      ← mul_assoc,div_mul_eq_mul_div,← mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx (n-l))
        (by positivity)).trans (pow_div_factorial_le_exp _ (by positivity) _)) (by positivity)
  rw [spike,if_neg hl,abs_zero]
  positivity

end Column

section Production

open scoped ContDiff
open Real

variable {r D z ε A : ℝ} {d : ℕ → ℝ} {χ : ℝ → ℝ} {n : ℕ} {w : Weight}

lemma distribute {x : ℝ} (hz : 0 < z) (he : 0 < ε) (hx : |x| * (ε*z) ≤ n) (l : ℕ) :
    |spike n 1 l x| ≤ ((exp 1/ε)^n / z^n) * ε^l * z^l := by
  simpa only [mul_pow,div_pow,div_div, mul_assoc]
    using spike_size (mul_pos he hz) hx l

lemma Mask.charge (hm : Mask r D d χ) (hD : 0 < D)
    (hc : ∀ k, (∏ i ∈ range k, 1/d i) ≤ A^n * ε^k * price w z k)
    (k : ℕ) (x : ℝ) :
    |iteratedDeriv k χ x| ≤ A^n * (16*D*ε)^k * price w z k := by
  apply (hm.cost k x).trans
  apply (mul_le_mul_of_nonneg_left (hc k) (by positivity : 0 ≤ (16*D)^k)).trans_eq
  rw [mul_pow (16*D) ε]
  ring

theorem Mask.production (hm : Mask r D d χ) (hD : 0 < D) (hA : 0 < A)
    (he : 0 < ε) (he' : ε ≤ 1) (hz : 0 < z) (hr : r*z ≤ n)
    (hc : ∀ k, (∏ i ∈ range k, 1/d i) ≤ A^n * ε^k * price w z k)
    (j : ℕ) (x : ℝ) :
    |iteratedDeriv j (column n χ) x| ≤
      (exp 1/ε*A)^n / z^n * ((1+16*D)*ε)^j * price w z j := by
  have hq := price_pos w z j
  rcases le_or_gt |x| r with hx|hx
  case inr => rw [hm.vanish hx,abs_zero]; positivity
  have hx' : |x| * (ε*z) ≤ n :=
    (mul_le_mul hx (mul_le_of_le_one_left hz.le he') (by positivity)
      ((abs_nonneg _).trans hx)).trans hr
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)
  rw [column,iteratedDeriv_mul (((spike_all n 1).1.contDiffAt).of_le hj)
    (hm.smooth.contDiffAt.of_le hj)]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show (1+16*D)*ε = ε + 16*D*ε by ring,add_pow,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have hij := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [(spike_all n 1).2 i,abs_mul,abs_mul,Nat.abs_cast]
  calc
    _ ≤ (j.choose i:ℝ) * ((exp 1/ε)^n / z^n * ε^i * z^i) *
          (A^n * (16*D*ε)^(j-i) * price w z (j-i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (distribute hz he hx' i) (by positivity))
          (hm.charge hD hc (j-i) x) (abs_nonneg _) (by positivity)
    _ = (exp 1/ε*A)^n / z^n * (ε^i * (16*D*ε)^(j-i) * (j.choose i:ℝ)) *
          (z^i * price w z (j-i)) := by rw [mul_pow (exp 1/ε) A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price_shift w hz hij) (by positivity)

end Production

section Family

open scoped ContDiff
open Real

/-- The same family of functions must work at every scale. -/
structure Columns where
  f : ℕ → ℝ → ℝ
  cardinal : ∀ n, Cardinal n (f n)

def Columns.estimate (f : Columns) (P : ℕ → ℝ) (w : Weight) (b C h : ℝ) : Prop :=
  ∀ n j : ℕ, ∀ x : ℝ, P n * |iteratedDeriv j (f.f n) x| ≤ C*b^n*h^j*w.M j

def Columns.roumieu (f : Columns) (P : ℕ → ℝ) (w : Weight) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ h C, 1 ≤ h ∧ 1 ≤ C ∧ f.estimate P w (1/b) C h

def Columns.beurling (f : Columns) (P : ℕ → ℝ) (w : Weight) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ b, 1 ≤ b ∧ f.estimate P w b 1 h

variable {P : ℕ → ℝ} {w : Weight} {r : ℕ → ℝ} {d : ℕ → ℕ → ℝ} {D : ℝ}

lemma constant_control (hp : P 0 = 1) {b h C : ℝ} (hc : 1 ≤ C) (hh : 0 < h)
    (w : Weight) (j : ℕ) (x : ℝ) :
    P 0 * |iteratedDeriv j (fun _ => (1:ℝ)) x| ≤ C*b^0*h^j*w.M j := by
  rw [hp,iteratedDeriv_const,pow_zero,mul_one]
  split
  · subst j; simpa
  · have hC := zero_lt_one.trans_le hc
    have hm := w.M_pos j
    rw [abs_zero,mul_zero]
    positivity

theorem make_columns (hD : 0 < D) (hr : ∀ n : ℕ, 0 < n → 0 < r n)
    (hd : ∀ n : ℕ, 0 < n → (∀ i, 0 < d n i) ∧ Summable (d n) ∧
      (∑' i, d n i) ≤ D*r n) :
    ∃ f : Columns, f.f 0 = (fun _ => 1) ∧ ∀ n : ℕ, 0 < n →
      ∀ {v : Weight} {ε A : ℝ}, 0 < A → 0 < ε → ε ≤ 1 →
      (∀ k, (∏ i ∈ range k, 1/d n i) ≤ A^n * ε^k * price v ((n:ℝ)/r n) k) →
      ∀ j x, |iteratedDeriv j (f.f n) x| ≤
       (exp 1/ε*A)^n / ((n:ℝ)/r n)^n * ((1+16*D)*ε)^j * price v ((n:ℝ)/r n) j := by
  have hm (n : ℕ) (hn : 0 < n) : ∃ χ, Mask (r n) D (d n) χ := by
    obtain ⟨ha,hb,hc⟩ := hd n hn
    exact Box.make (hr n hn) hD ha hb hc
  choose! χ hχ using hm
  let F : ℕ → ℝ → ℝ := fun n => if 0 < n then column n (χ n) else fun _ => 1
  have hcard (n : ℕ) : Cardinal n (F n) := by
    unfold F
    split
    · rename_i hn
      exact (hχ n hn).cardinal (hr n hn) n
    · rename_i hn
      rw [show n = 0 by omega]
      exact cardinal_constant
  refine ⟨⟨F,hcard⟩,by simp [F],?_⟩
  intro n hn v ε A hA he he' hu j x
  have hl := hr n hn
  show |iteratedDeriv j (F n) x| ≤ _
  rw [show F n = column n (χ n) from if_pos hn]
  exact (hχ n hn).production hD hA he he' (div_pos (by positivity) hl)
    (by rw [mul_div_cancel₀ _ hl.ne']) hu j x

end Family

section ProduceB

open Real
variable {P : ℕ → ℝ} {w : Weight} {r : ℕ → ℝ} {A : ℝ}

/-- One construction, followed by a free choice of output scale. -/
theorem Radii.columns (hp : ∀ n, 0 < P n) (h0 : P 0 = 1) (hs : Radii w P A r) :
    ∃ f : Columns, f.beurling P w := by
  obtain ⟨D,hD,hd⟩ := hs.all_widths
  obtain ⟨f,hf0,hf⟩ := make_columns (d := fun n => width w (r n) n)
    hD hs.pos hd
  refine ⟨f,?_⟩
  intro h hh
  let ε := min 1 (h/(1+16*D))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have hz : (1+16*D)*ε ≤ h := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨L,hL,hl⟩ := hs.costs he
  have hL' := zero_lt_one.trans_le hL
  have hA := zero_lt_one.trans_le hs.base
  let b := max 1 (exp 1/ε*L*A)
  refine ⟨b,le_max_left _ _,?_⟩
  intro n j x
  rcases n.eq_zero_or_pos with hn|hn
  · rw [hn,hf0]
    exact constant_control h0 le_rfl hh w j x
  have hu := hf n hn hL' he he' (hl n hn) j x
  have hp' := hp n
  have hm := w.M_pos j
  have hh' := hs.price hn j
  let z := (n:ℝ)/r n
  calc
    _ ≤ P n*((exp 1/ε*L)^n / z^n * ((1+16*D)*ε)^j * Linear.price w z j) :=
      mul_le_mul_of_nonneg_left hu hp'.le
    _ = (exp 1/ε*L)^n * ((1+16*D)*ε)^j * (P n / z^n * Linear.price w z j) := by ring
    _ ≤ (exp 1/ε*L)^n * ((1+16*D)*ε)^j * (A^n*w.M j) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = 1*(exp 1/ε*L*A)^n*((1+16*D)*ε)^j*w.M j := by rw [mul_pow (exp 1/ε*L) A]; ring
    _ ≤ _ := by
      have hb : exp 1/ε*L*A ≤ b := le_max_right _ _
      gcongr

theorem B.columns (hp : ∀ n, 0 < P n) (h0 : P 0 = 1) (hs : B P w) :
    ∃ f : Columns, f.beurling P w := by
  obtain ⟨_,_,ht⟩ := hs.radii (fun i _ => hp i)
  exact ht.columns hp h0

end ProduceB

section ProduceR

open Real

variable {P : ℕ → ℝ} {w : Weight}

theorem roumieu_masks (w : Weight) :
    ∃ f : Columns, f.f 0 = (fun _ => 1) ∧ ∀ n : ℕ, 0 < n →
      ∀ j x, |iteratedDeriv j (f.f n) x| ≤
        exp 1^n / w.level n^n * 33^j * price w (w.level n) j := by
  let d (n i : ℕ) := 1 / w.d (w.R (n-1)) i
  have hd (n : ℕ) (_ : 0 < n) :
      (∀ i, 0 < d n i) ∧ Summable (d n) ∧ (∑' i, d n i) ≤ 2*w.R (n-1) :=
    ⟨fun i => one_div_pos.mpr (w.d_pos _ _),w.d_summable _,w.length_sum (w.R_pos _)⟩
  obtain ⟨f,h0,hf⟩ := make_columns (d := d) (r := fun n => w.R (n-1))
    (by norm_num : (0:ℝ) < 2) (fun n _ => w.R_pos _) hd
  refine ⟨f,h0,?_⟩
  intro n hn j x
  have hc (k : ℕ) : (∏ i ∈ range k, 1/d n i) ≤
      (1:ℝ)^n * 1^k * price w ((n:ℝ)/w.R (n-1)) k := by
    simp [d,Weight.d,order_contact w hn,price]
  simpa only [Weight.level,div_one,mul_one,show (1+16*2:ℝ) = 33 by norm_num]
    using hf n hn zero_lt_one zero_lt_one le_rfl hc j x

theorem R.columns (hp : ∀ n, 0 < P n) (h0 : P 0 = 1) (hs : R P w) :
    ∃ f : Columns, f.roumieu P w := by
  obtain ⟨f,hf0,hf⟩ := roumieu_masks w
  refine ⟨f,?_⟩
  intro b hb
  let a := max 1 b
  have ha : 1 ≤ a := le_max_left _ _
  have hab : b ≤ a := le_max_right _ _
  have ha' := zero_lt_one.trans_le ha
  have he := one_le_exp (show (0:ℝ) ≤ 1 from zero_le_one)
  obtain ⟨H,C,hH,hC,hu⟩ := hs _ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ha he) he)
  have hc := zero_lt_one.trans_le hC
  have hh := zero_lt_one.trans_le hH
  refine ⟨33*H,C,by linarith,hC,?_⟩
  intro n j x
  rcases n.eq_zero_or_pos with hn|hn
  · rw [hn,hf0]
    exact constant_control h0 hC (by positivity) w j x
  have hi := R.price hH hc hn (hu n hn) j
  have hm := w.M_pos j
  have hpos := hp n
  have hz := w.level_pos hn
  let z := w.level n
  apply (mul_le_mul_of_nonneg_left (hf n hn j x) hpos.le).trans
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < a^n*exp 1^n)).mp
  calc
    _ = 33^j*((a*exp 1*exp 1)^n*P n/z^n * Linear.price w z j) := by
      unfold z
      rw [mul_pow (a*exp 1),mul_pow a]
      ring
    _ ≤ 33^j * (C*exp (n:ℝ)*H^j*w.M j) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = a^n*exp 1^n * (C*(1/a)^n*(33*H)^j*w.M j) := by
      rw [← exp_nat_mul,mul_one,div_pow,one_pow,mul_pow]
      field_simp
    _ ≤ _ := by gcongr

end ProduceR

end MixedWhitney.Linear
