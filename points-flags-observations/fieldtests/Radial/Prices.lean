import Radial.Laws

/-! # Explicit prices for the whole family of radial intervals -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Tuning

variable {d N m : ℕ} {X M r δ θ : ℝ}

/-- Explicit parameters. The band is [X,N]. T and S are measured
in coarse and fine units, respectively. -/
def tuning (X : ℝ) (N m : ℕ) (M r δ : ℝ) : Plan where
  N := N
  r := r
  D := 1
  R := 3
  T := X^2
  M := M
  S := N / X^5
  K := ⌈(N:ℝ) / X^7⌉₊
  h := X
  H := N
  q := 1 / (((m:ℝ)+1)*N)
  B := X
  δ := δ

lemma frequencies (hx : 4 ≤ X) (hn : X^7 ≤ (N:ℝ)) :
    0 < ⌈(N:ℝ) / X^7⌉₊ ∧
    (⌈(N:ℝ) / X^7⌉₊:ℝ) * X ≤ 2*N / X^6 := by
  have hp : 0 < X := by linarith
  have hw : 1 ≤ (N:ℝ)/X^7 := (one_le_div (by positivity)).mpr hn
  constructor
  · exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hw)
  have hh := Nat.ceil_lt_add_one (le_trans zero_le_one hw)
  apply le_trans (mul_le_mul_of_nonneg_right hh.le hp.le)
  calc
    _ ≤ (2*(N/X^7))*X := mul_le_mul_of_nonneg_right (by linarith) hp.le
    _ = _ := by field_simp

theorem tuning_valid (hx : 4 ≤ X) (hn : X^7 ≤ (N:ℝ)) (hN : 1 < N)
    (hm : 0 ≤ M) (hu : 2*(M*3+1) ≤ X) (hr : 0 < r) (he : 0 ≤ δ) :
    (tuning X N m M r δ).Valid := by
  have hp : 0 < X := by linarith
  obtain ⟨hk,hf⟩ := frequencies hx hn
  refine ⟨hN,hr,by norm_num [tuning],hm,sq_nonneg _,?_,hk,hp,?_,?_,?_,hp.le,he⟩
  · dsimp [tuning]
    positivity
  · apply hf.trans
    change 2 * (N:ℝ) / X^6 ≤ N
    rw [div_le_iff₀ (by positivity),mul_comm 2]
    have hb : 2 ≤ X^6 := by
      have hi := pow_le_pow_right₀ (by linarith : 1 ≤ X) (by decide : 1 ≤ 6)
      linarith only [hi,hx]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  · dsimp [tuning]
    apply le_trans (mul_le_mul_of_nonneg_right hf (by positivity))
    calc
      _ = N / X^6 * (2*(M*3+1)) := by ring
      _ ≤ N / X^6 * X := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by field_simp
  dsimp [tuning]
  positivity

end Tuning

section CoverPrice

variable {d N m : ℕ} {X M r δ θ : ℝ}

lemma covering_price (hx : 4 ≤ X) (hm : 0 ≤ M) (hu : 2*(M*3+1) ≤ X)
    (hN : 1 < N) (h : X^(5*d+10) ≤ exp (θ * log N)) :
    spread d (X^2) * Directions.budget d (width θ N) M 3 ≤ N / X^10 := by
  have hp : 0 < X := by linarith
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd : 2 * X^2 + 5 ≤ X^3 := by
    nlinarith only [hx,mul_nonneg (show 0 ≤ X-4 by linarith) (sq_nonneg X),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hx 2]
  have he : 2 * (M*3) + 5 ≤ X^2 := by nlinarith
  unfold spread Directions.budget width
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hd d)
      (pow_le_pow_left₀ (by positivity) he d) (by positivity) (by positivity))
    (exp_pos _).le)
  rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log hn]
  have hi := div_le_div_of_nonneg_left hn.le (pow_pos hp _) h
  apply le_trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [← mul_pow,← pow_add,pow_add X (5*d) 10,pow_mul X 5 d]
  norm_num
  exact le_of_eq (by field_simp)

end CoverPrice

section Payment

variable {d N m : ℕ} {X M r δ θ : ℝ}

lemma price_per_interval (hx : 4 ≤ X) (hN : 1 < N) :
    X / (⌈(N:ℝ)/X^7⌉₊:ℝ) + m * (1 / (((m:ℝ)+1)*N)) ≤ 2*X^8 / N := by
  have hp : 0 < X := by linarith
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ha : X / (⌈(N:ℝ)/X^7⌉₊:ℝ) ≤ X^8 / N := by
    apply (div_le_div_of_nonneg_left hp.le (by positivity) (Nat.le_ceil _)).trans
    exact le_of_eq (by field_simp)
  have hb : (m:ℝ) * (1 / (((m:ℝ)+1)*N)) ≤ 1/N := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ m+1 by linarith) (by positivity))
    exact le_of_eq (by field_simp)
  have hc : (1:ℝ) ≤ X^8 := one_le_pow₀ (by linarith)
  exact (add_le_add ha (hb.trans (div_le_div_of_nonneg_right hc hn.le))).trans_eq
    (by ring)

theorem tuned_rate (hx : 4 ≤ X) (hm : 0 ≤ M) (hu : 2*(M*3+1) ≤ X)
    (hN : 1 < N) (h : X^(5*d+10) ≤ exp (θ * log N)) :
    (tuning X N m M r δ).charge d m θ ≤ 4 / X^2 := by
  have hp : 0 < X := by linarith
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hi := covering_price hx hm hu hN h
  have hb := price_per_interval (m := m) hx hN
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
    hb (by positivity) (by positivity))
  exact le_of_eq (by field_simp; norm_num)

end Payment

end LocalTest.Masked.Radial
end
