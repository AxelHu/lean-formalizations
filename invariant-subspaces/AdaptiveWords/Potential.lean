module
public import AdaptiveWords.Iteration
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section


open scoped BigOperators
namespace AdaptiveWords

def lap2 (e : ℕ → ℚ) (j : ℕ) : ℚ :=
  2 * e (j+1) - e j - e (j+2)

def weight (n j : ℕ) : ℚ := ((j : ℚ)+1) * ((n : ℚ)-j)

def area (e : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, e (j+1)

theorem weighted_first (e : ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℚ)+1) * lap2 e j =
      ((n : ℚ)+1)*e n - (n : ℚ)*e (n+1) - e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold lap2
    push_cast
    ring

theorem weighted_lap2 (e : ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range n, weight n j * lap2 e j =
      2*area e n - (n : ℚ)*(e 0 + e (n+1)) := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have eq (j : ℕ) : weight (n+1) j * lap2 e j =
      weight n j * lap2 e j + ((j : ℚ)+1)*lap2 e j := by
      unfold weight
      push_cast
      ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib, ih, weighted_first]
    unfold weight lap2 area
    rw [Finset.sum_range_succ]
    push_cast
    ring

theorem sum_indices (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℚ)+1) = (n : ℚ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_weights (n : ℕ) :
    ∑ j ∈ Finset.range n, weight n j = (n : ℚ)*(n+1)*(n+2)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have eq (j : ℕ) : weight (n+1) j = weight n j + ((j : ℚ)+1) := by
      unfold weight
      push_cast
      ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib, ih, sum_indices]
    unfold weight
    push_cast
    ring

def K (n : ℕ) : ℚ := (n : ℚ)*(n+1)*(n+2)/6

def delta (e : ℕ → ℚ) (j : ℕ) : ℚ := lap2 e j / 2

theorem potential_identity (e : ℕ → ℚ) (n : ℕ)
    (h0 : e 0 = 0) (hD : e (n+1) = 0) :
    ∑ j ∈ Finset.range n, weight n j * delta e j = area e n := by
  have hh := weighted_lap2 e n
  rw [h0, hD] at hh
  unfold delta
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  linarith

theorem weight_nonneg (n j : ℕ) (hj : j < n) : 0 ≤ weight n j := by
  unfold weight
  apply mul_nonneg (by positivity)
  have : (j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hj.le
  linarith

theorem K_pos (n : ℕ) (hn : 0 < n) : 0 < K n := by
  unfold K
  have : (0 : ℚ) < n := by exact_mod_cast hn
  positivity

theorem K_ge_one (n : ℕ) (hn : 0 < n) : 1 ≤ K n := by
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℚ) ≤ (n : ℚ)+1 := by linarith
  have h3 : (3 : ℚ) ≤ (n : ℚ)+2 := by linarith
  unfold K
  have h12 := mul_le_mul h1 h2 (by norm_num) (by positivity : (0:ℚ) ≤ n)
  have h123 := mul_le_mul h12 h3 (by norm_num) (by positivity : 0 ≤ (n:ℚ)*(n+1))
  linarith

theorem exists_big_delta (e : ℕ → ℚ) (n : ℕ) (hn : 0 < n)
    (h0 : e 0 = 0) (hD : e (n+1) = 0) :
    ∃ j < n, area e n / K n ≤ delta e j := by
  by_contra! hh
  have strict : ∑ j ∈ Finset.range n, weight n j * delta e j <
      ∑ j ∈ Finset.range n, weight n j * (area e n / K n) := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_left (hh j (Finset.mem_range.mp hj)).le
        (weight_nonneg n j (Finset.mem_range.mp hj))
    · refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
      apply mul_lt_mul_of_pos_left (hh 0 hn)
      unfold weight
      have : (0:ℚ) < n := by exact_mod_cast hn
      simpa using this
  rw [potential_identity e n h0 hD, ← Finset.sum_mul, sum_weights] at strict
  change area e n < K n * (area e n / K n) at strict
  have hne : K n ≠ 0 := (K_pos n hn).ne'
  rw [← mul_div_assoc, mul_comm (K n), mul_div_cancel_right₀ _ hne] at strict
  exact (lt_irrefl _) strict


def line (r : ℕ) (n k : ℕ) : ℚ := (r : ℚ)*k/(n+1)
def error (h : ℕ → ℚ) (r n : ℕ) : ℕ → ℚ := fun k => h k - line r n k

theorem line_mid (r n j : ℕ) :
    (line r n j + line r n (j+2))/2 = line r n (j+1) := by
  unfold line
  push_cast
  ring

theorem change_ge_line (h : ℕ → ℚ) (r n j : ℕ) (hj : j < n)
    (hge : ∀ k ≤ n+1, line r n k ≤ h k) :
    ∀ k ≤ n+1, line r n k ≤ changeRank h (j+1) k := by
  intro k hk
  unfold changeRank
  by_cases heq : k = j+1
  · subst k
    simp [Nat.add_assoc]
    rw [← line_mid r n j]
    have h1 := hge j (by omega)
    have h2 := hge (j+2) (by omega)
    linarith
  · simpa only [ite_eq_right heq] using hge k hk

theorem changeArea (h : ℕ → ℚ) (r n j : ℕ) (hj : j < n) :
    area (error (changeRank h (j+1)) r n) n =
      area (error h r n) n - delta (error h r n) j := by
  unfold area
  have eq (i : ℕ) : error (changeRank h (j+1)) r n (i+1) =
      error h r n (i+1) - if i = j then delta (error h r n) j else 0 := by
    by_cases hh : i = j
    · subst i
      simp [error, changeRank, delta, lap2, Nat.add_assoc]
      have hmid := line_mid r n j
      linarith
    · simp [error, changeRank, hh]
  simp_rw [eq, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]

def factor (n : ℕ) : ℚ := 1 - 1 / K n

theorem factor_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ factor n := by
  unfold factor
  have hp := K_pos n hn
  have hk := K_ge_one n hn
  have hh : 1 / K n ≤ 1 := (div_le_one hp).mpr hk
  linarith

theorem factor_lt_one (n : ℕ) (hn : 0 < n) : factor n < 1 := by
  unfold factor
  have hh : 0 < 1 / K n := div_pos (by norm_num) (K_pos n hn)
  linarith

theorem envelope_ge_line (h : ℕ → ℚ) (r n : ℕ) (js : List ℕ)
    (hge : ∀ k ≤ n+1, line r n k ≤ h k)
    (hjs : ∀ j ∈ js, 0 < j ∧ j < n+1) :
    ∀ k ≤ n+1, line r n k ≤ envelope h js k := by
  induction js with
  | nil => exact hge
  | cons j js ih =>
    have hp := hjs j (List.mem_cons_self ..)
    have heq : j-1+1 = j := by omega
    rw [envelope, ← heq]
    exact change_ge_line _ r n (j-1) (by omega)
      (ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk)))

theorem area_nonneg (h : ℕ → ℚ) (r n : ℕ)
    (hge : ∀ k ≤ n+1, line r n k ≤ h k) : 0 ≤ area (error h r n) n := by
  apply Finset.sum_nonneg
  intro j hj
  unfold error
  exact sub_nonneg.mpr (hge (j+1) (by have := Finset.mem_range.mp hj; omega))

theorem exists_contracting_ranks (h : ℕ → ℚ) (r n : ℕ) (hn : 0 < n)
    (h0 : h 0 = line r n 0) (hD : h (n+1) = line r n (n+1))
    (_hge : ∀ k ≤ n+1, line r n k ≤ h k) (steps : ℕ) :
    ∃ js : List ℕ, js.length = steps ∧ (∀ j ∈ js, 0 < j ∧ j < n+1) ∧
      area (error (envelope h js) r n) n ≤ factor n ^ steps * area (error h r n) n := by
  induction steps with
  | zero => exact ⟨[], rfl, by simp, by simp [envelope]⟩
  | succ steps ih =>
    obtain ⟨js, hlen, hjs, harea⟩ := ih
    have h0' : error (envelope h js) r n 0 = 0 := by
      unfold error
      rw [envelope_fixed h js 0 (fun hh => (Nat.lt_irrefl 0) (hjs 0 hh).1), h0, sub_self]
    have hD' : error (envelope h js) r n (n+1) = 0 := by
      unfold error
      rw [envelope_fixed h js (n+1) (fun hh => (Nat.lt_irrefl (n+1)) (hjs (n+1) hh).2),
        hD, sub_self]
    obtain ⟨j, hj, hδ⟩ := exists_big_delta (error (envelope h js) r n) n hn h0' hD'
    refine ⟨(j+1)::js, by simp [hlen], ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with heq | hmem
      · omega
      · exact hjs k hmem
    · rw [envelope, changeArea _ r n j hj, pow_succ]
      have hstep : area (error (envelope h js) r n) n - delta (error (envelope h js) r n) j ≤
          factor n * area (error (envelope h js) r n) n := by
        unfold factor
        rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
        linarith
      have hmult := mul_le_mul_of_nonneg_left harea (factor_nonneg n hn)
      calc
        _ ≤ _ := hstep
        _ ≤ _ := hmult
        _ = _ := by ring

theorem error_le_area (h : ℕ → ℚ) (r n : ℕ)
    (hge : ∀ k ≤ n+1, line r n k ≤ h k)
    (k : ℕ) (hk : 0 < k ∧ k < n+1) :
    error h r n k ≤ area (error h r n) n := by
  have e : k - 1 + 1 = k := by omega
  rw [← e]
  unfold area
  apply Finset.single_le_sum (f := fun j => error h r n (j+1))
  · intro j hj
    exact sub_nonneg.mpr (hge (j+1) (by have := Finset.mem_range.mp hj; omega))
  · exact Finset.mem_range.mpr (by omega)

theorem exists_steps (n : ℕ) (hn : 0 < n) (a ε : ℚ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ steps : ℕ, factor n ^ steps * a ≤ ε := by
  have hp : 0 < ε/(a+1) := div_pos hε (by positivity)
  obtain ⟨steps, hs⟩ := exists_pow_lt_of_lt_one hp (factor_lt_one n hn)
  refine ⟨steps, ?_⟩
  have hqpo : 0 ≤ factor n ^ steps := pow_nonneg (factor_nonneg n hn) _
  have hmul := (lt_div_iff₀ (show 0 < a+1 by positivity)).mp hs
  linarith

end AdaptiveWords

end
