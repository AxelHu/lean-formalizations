import LWOneSided
import WHCap

/-!
The two orders of estimates for positive coordinate tests. The Beurling
obstruction and preparation for the Roumieu one.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Conditions

/-- One family, labelled by the amplitude of the n-th derivative.
All the other derivatives at the origin may be positive. -/
structure Rays (P : ℕ → ℝ) where
  pos : ∀ n : ℕ, 0 < n → 0 < P n
  F : ℕ → ℕ → ℝ → ℝ
  tower : ∀ n : ℕ, 0 < n → Tower (F n) 1
  dominates : ∀ n : ℕ, 0 < n → Majorizes (F n) n (P n)

variable {P : ℕ → ℝ}

def Rays.beurling (g : Rays P) (w : Weight) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ b : ℝ, 1 ≤ b ∧
    ∀ n : ℕ, 0 < n → Bounds w (g.F n) 1 (b^n) h

def Rays.roumieu (g : Rays P) (w : Weight) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ H C : ℝ, 1 ≤ H ∧ 1 ≤ C ∧
    ∀ n : ℕ, 0 < n → Bounds w (g.F n) 1 (C/b^n) H

/-- Condition (B) written without fractional powers, and including i=n. -/
def B (P : ℕ → ℝ) (w : Weight) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ u : ℝ, 0 < u → ∃ K : ℕ, 1 ≤ K ∧
    ∀ n : ℕ, 0 < n → ∀ i ≤ n,
      P n * (u * w.R (K*n))^(n-i) ≤ A^n*w.M i*(n:ℝ)^(n-i)

/-- Condition (R) at all input scales. -/
def R (P : ℕ → ℝ) (w : Weight) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ H C : ℝ, 1 ≤ H ∧ 1 ≤ C ∧
    ∀ n : ℕ, 0 < n → ∀ i ≤ n, b^n*P n ≤ C * H^i * w.M i * w.level n^(n-i)

lemma factorial_cap (i n : ℕ) : ((n-i).factorial:ℝ) ≤ (n:ℝ)^(n-i) := by
  exact_mod_cast (Nat.factorial_le_pow (n-i)).trans
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

lemma terminal_decay {K n i : ℕ} {h b : ℝ} (hn : 0 < n) (hi : i ≤ n)
    (hh : 0 < h) (hb : 0 < b) (hk : 8*b*max 1 h ≤ (2:ℝ)^K) :
    4*b^n*2^i/2^(K*n)*h^i ≤ 1 := by
  have h8 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ n from hn)
  rw [pow_one] at h8
  have hmax : (1:ℝ) ≤ max 1 h := le_max_left _ _
  have h2 : (2:ℝ)^i ≤ 2^n := pow_le_pow_right₀ (by norm_num) hi
  have h3 : h^i ≤ (max 1 h)^n :=
    (pow_le_pow_left₀ hh.le (le_max_right _ _) _).trans (pow_le_pow_right₀ hmax hi)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hk n)
  rw [show 8*b*max 1 h = 4*b*2*max 1 h by ring]
  simp only [mul_pow]
  gcongr

lemma length_choice (w : Weight) {a b : ℝ} (ha : 0 < a) :
    ∃ K : ℕ, 1 ≤ K ∧ w.R K < a ∧ b ≤ (2:ℝ)^K := by
  obtain ⟨l,hl⟩ := w.exists_tail ha
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  refine ⟨l+m+1,by omega,?_,?_⟩
  · exact (w.R_anti.antitone (show l ≤ l+m+1 by omega)).trans_lt hl
  · exact hm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))

end Conditions

section Beurling

variable {P : ℕ → ℝ} {w : Weight}

theorem Rays.necessary_B (g : Rays P) (hb : g.beurling w) : B P w := by
  obtain ⟨a,ha,ha'⟩ := hb 1 zero_lt_one
  refine ⟨2*a, by linarith, ?_⟩
  intro u hu
  let h := 1/(8*u)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨b,hb0,hb'⟩ := hb h hh
  have hp := zero_lt_one.trans_le hb0
  obtain ⟨K,hK,hR,hk⟩ := length_choice (b := 8*b*max 1 h) w (one_div_pos.mpr hu)
  refine ⟨K,hK,?_⟩
  intro n hn i hi
  have hK' : K ≤ K*n := Nat.le_mul_of_pos_right K hn
  have hkn : n ≤ K*n := Nat.le_mul_of_pos_left n hK
  let t := u*w.R (K*n)
  have hr := w.R_pos (K*n)
  have ht : 0 < t := mul_pos hu hr
  have hl : t ≤ 1 := by
    rw [show t = w.R (K*n)*u by unfold t;ring]
    exact (le_div_iff₀ hu).mp ((w.R_anti.antitone hK').trans hR.le)
  have hcost : 4*h*t < w.R (K*n) := by
    rw [show 4*h*t = w.R (K*n)/2 by unfold h t;field_simp;ring]
    linarith
  have hlow : g.F n i t ≤ a^n*w.M i := by
    have h := (le_abs_self _).trans (ha' n hn i t ⟨ht.le,hl⟩)
    simpa only [one_pow, mul_one] using h
  have hread := read_tail (pow_pos hp n) hh (g.pos n hn).le ht.le
    (restrict_tower (g.tower n hn) hl) (restrict_bounds (hb' n hn) hl)
    (g.dominates n hn) hi hkn hcost hlow
  have hs := terminal_decay hn hi hh hp hk
  have hs' : a^n + 4*b^n*2^i/2^(K*n)*h^i ≤ (2*a)^n := by
    have htwo := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ n from hn)
    rw [pow_one] at htwo
    rw [mul_pow]
    nlinarith only [hs,htwo,one_le_pow₀ ha (n := n)]
  have hm := w.M_pos i
  rw [mon, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hread
  apply hread.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right hs' hm.le) (factorial_cap i n)
    (by positivity) (by positivity)

end Beurling

section Block

variable (w : Weight)

lemma block_upper {n i : ℕ} (hi : i ≤ n) {x : ℝ}
    (hx : w.u (n-1) ≤ x) : w.M n ≤ w.M i * x^(n-i) := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ n hi ih =>
    have hn : w.u (n-1) ≤ x := (w.mono (by omega)).trans hx
    have hp := (w.positive _).trans_le hn
    rw [Weight.M_succ, show n+1-i = n-i+1 by omega, pow_succ, ← mul_assoc]
    have hm := w.M_pos i
    exact mul_le_mul (ih hn) hx (w.positive _).le (by positivity)

lemma drop_le {a b : ℕ} (hab : a ≤ b) :
    w.R a ≤ (↑(b-a:ℕ) : ℝ)/w.u a + w.R b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h := one_div_le_one_div_of_le (w.positive a) (w.mono hab)
    rw [show b+1-a=b-a+1 by omega, Nat.cast_add, Nat.cast_one,add_div]
    linarith only [ih,h,w.R_decomp b]

/-- Long tails allow propagation. If propagation is too short, either
the n-th quotient is cheap or a positive fraction of subsequent
quotients are still affordable for a Taylor estimate. -/
theorem blocks {n D K : ℕ} (hn : 0 < n) (hd : 0 < D) (hk : 2 ≤ K) :
    w.R (n-1)/2 ≤ w.R (K*n) ∨
    w.u (n-1) ≤ 4*w.level n / D ∨
    w.u (n+n/D-1) ≤ 4*(K:ℝ)*w.level n := by
  let j := n + n/D
  have hu := w.positive (n-1)
  have hv := w.positive (j-1)
  have hr := w.R_pos (n-1)
  have hnk : j ≤ K*n := by
    have he : n/D ≤ n := Nat.div_le_self n D
    have ht := Nat.mul_le_mul_right n hk
    unfold j
    omega
  have hlow : n-1 ≤ j-1 := Nat.sub_le_sub_right (Nat.le_add_right _ _) 1
  have hpre := drop_le w hlow
  rw [show j-1-(n-1) = n/D by unfold j;rw [Nat.add_comm n (n/D),Nat.add_sub_assoc hn,Nat.add_sub_cancel]] at hpre
  have hpost := drop_le w (show j-1 ≤ K*n by omega)
  have hq : ((n/D:ℕ):ℝ)*D ≤ n := by exact_mod_cast Nat.div_mul_le_self n D
  have he : ((K*n-(j-1):ℕ):ℝ) ≤ (K:ℝ)*n := by exact_mod_cast Nat.sub_le _ _
  by_cases ha : w.u (n-1) ≤ 4*w.level n / D
  · exact Or.inr (Or.inl ha)
  by_cases hb : w.u (j-1) ≤ 4*(K:ℝ)*w.level n
  · exact Or.inr (Or.inr hb)
  have ha' := (div_lt_iff₀ (by positivity : (0:ℝ) < D)).mp (not_le.mp ha)
  have hb' := not_le.mp hb
  rw [Weight.level, ← mul_div_assoc, div_lt_iff₀ hr] at ha' hb'
  have hp : ((n/D:ℕ):ℝ)/w.u (n-1) ≤ w.R (n-1)/4 := by
    rw [div_le_iff₀ hu]
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < D)).mp
    linarith only [ha',hq]
  have hs : ((K*n-(j-1):ℕ):ℝ)/w.u (j-1) ≤ w.R (n-1)/4 := by
    rw [div_le_iff₀ hv]
    linarith only [hb',he]
  exact Or.inl (by linarith only [hpre,hpost,hp,hs])

end Block

section Probe

open Real

variable {w : Weight}

/-- The same readout for the long and short tails. The scale of the
experiment is g, so the time is R/g. -/
lemma probe {n i : ℕ} {b g a E C H V : ℝ} (hn : 0 < n)
    (hb : 0 < b) (hg : 1 ≤ g) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hh : 1 ≤ H) (hv : 0 ≤ V)
    (h1 : a * mon (w.R (n-1)/g) (n-i) ≤ C/(b*g)^n*H^i*w.M i + E)
    (h2 : b^n*g^(n-i)*E ≤ V*w.M i) :
    b^n*a ≤ (C+V)*H^i*w.M i*w.level n^(n-i) := by
  have hm := w.M_pos i
  have hl := w.level_pos hn
  have hr := w.R_pos (n-1)
  have gp := zero_lt_one.trans_le hg
  have hp := zero_lt_one.trans_le hh
  have ht : 1 ≤ g^(n-i)*mon (w.R (n-1)/g) (n-i)*w.level n^(n-i) := by
    rw [Weight.level, mon,div_eq_mul_inv _ (↑(n-i).factorial:ℝ)]
    rw [← mul_assoc, mul_right_comm _ _ (((n:ℝ)/_)^(n-i)), ← mul_pow, ← mul_pow,
      show g * (w.R (n-1)/g) * ((n:ℝ)/w.R (n-1)) = n by field_simp]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),one_mul]
    exact factorial_cap _ _
  have hlow : b^n*g^(n-i)*(C/(b*g)^n*H^i*w.M i) ≤ C*H^i*w.M i := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hg (Nat.sub_le _ _)) (pow_pos hb _).le) (by positivity))
    rw [← mul_pow]
    field_simp
    exact le_rfl
  calc
    _ ≤ b^n*a*(g^(n-i)*mon (w.R (n-1)/g) (n-i)*w.level n^(n-i)) :=
      le_mul_of_one_le_right (by positivity) ht
    _ = b^n*g^(n-i)*(a*mon (w.R (n-1)/g) (n-i))*w.level n^(n-i) := by ring
    _ ≤ b^n*g^(n-i)*(C/(b*g)^n*H^i*w.M i + E)*w.level n^(n-i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_add,add_mul C V,add_mul]
      apply add_le_add
      · exact hlow
      · exact h2.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hv (one_le_pow₀ hh)) hm.le)

lemma scaled_remainder {n d : ℕ} {g : ℝ} (hg : 0 < g) :
    (g*w.level n)^d * mon (w.R (n-1)/g) d ≤ (4:ℝ)^n := by
  have hr := w.R_pos (n-1)
  rw [mon,← mul_div_assoc,← mul_pow,Weight.level,
    show g * ((n:ℝ)/w.R (n-1)) * (w.R (n-1)/g) = n by field_simp]
  apply (Real.pow_div_factorial_le_exp _ (by positivity) d).trans
  have he := pow_le_pow_left₀ (exp_pos 1).le exp_le_four n
  simpa only [← exp_nat_mul, mul_one] using he

end Probe

end MixedWhitney.Linear
