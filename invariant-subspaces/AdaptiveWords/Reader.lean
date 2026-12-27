module
public import AdaptiveWords.Potential

@[expose] public section

open Module
open scoped BigOperators
namespace AdaptiveWords
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def initial (r k : ℕ) : ℚ := (min r k : ℕ)

theorem initial_mono (r : ℕ) : Monotone (initial r) := by
  intro a b hab
  unfold initial
  exact_mod_cast min_le_min_left r hab

theorem initial_nonneg (r k : ℕ) : 0 ≤ initial r k := by
  unfold initial
  positivity

theorem initial_concave (r : ℕ) : DiscreteConcave (initial r) := by
  apply concave_local
  intro j
  unfold initial
  by_cases h1 : r ≤ j
  · simp [min_eq_left h1, min_eq_left (show r ≤ j+1 by omega),
      min_eq_left (show r ≤ j+2 by omega)]
  by_cases h2 : j+2 ≤ r
  · simp only [min_eq_right h2, min_eq_right (show j+1 ≤ r by omega),
      min_eq_right (show j ≤ r by omega)]
    push_cast
    linarith
  have hr : r = j+1 := by omega
  subst r
  simp only [min_eq_left (show j+1 ≤ j+2 by omega), min_self,
    min_eq_right (show j ≤ j+1 by omega)]
  push_cast
  linarith

theorem initial_ge_line (r n : ℕ) (hr : r ≤ n+1) (k : ℕ) (hk : k ≤ n+1) :
    line r n k ≤ initial r k := by
  unfold line initial
  have hp : 0 < (n:ℚ)+1 := by positivity
  apply (div_le_iff₀ hp).mpr
  by_cases h : r ≤ k
  · rw [min_eq_left h]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hk
  · rw [min_eq_right (by omega : k ≤ r), mul_comm (r:ℚ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hr

theorem initial_endpoint (r n : ℕ) (hr : r ≤ n+1) :
    initial r (n+1) = line r n (n+1) := by
  unfold initial line
  rw [min_eq_left hr]
  push_cast
  field_simp

theorem score_le_initial (W A : Submodule K V)
    [FiniteDimensional K W] [FiniteDimensional K A] :
    score W A ≤ initial (finrank K W) (finrank K A) := by
  have h1 := Submodule.finrank_mono (show W ⊓ A ≤ W from inf_le_left)
  have h2 := Submodule.finrank_mono (show W ⊓ A ≤ A from inf_le_right)
  unfold initial score
  exact_mod_cast le_min h1 h2

/-- Quantitative common distribution: an exact rational condition on the
number of steps, with no rounding, search over generators, or dimension of
the ambient space. All test spaces come after the choice of cs. D = n+1. -/
theorem uniform_steps (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) [FiniteDimensional K W]
    (n : ℕ) (hn : 0 < n) (hr : finrank K W ≤ n+1)
    (hobs : ∀ A : Submodule K V, FiniteDimensional K A → finrank K A < n+1 →
      (∀ i, A.map (T i) ≤ A) → W ⊓ A = ⊥)
    (steps : ℕ) (ε : ℚ) (hε : 0 ≤ ε)
    (hstep : factor n ^ steps * area (error (initial (finrank K W)) (finrank K W) n) n ≤ ε) :
    ∃ cs : List (Option I), cs.length = steps ∧
      ∀ A : Submodule K V, FiniteDimensional K A →
      mean (coinSet cs.length) (coinWeight cs.length) T W (selected cs) A ≤
        line (finrank K W) n (finrank K A) + ε := by
  let r := finrank K W
  let h := initial r
  have hge : ∀ k ≤ n+1, line r n k ≤ h k := initial_ge_line r n hr
  obtain ⟨js, hlen, hjs, harea⟩ := exists_contracting_ranks h r n hn
    (by simp [h, initial, line]) (initial_endpoint r n hr) hge steps
  obtain ⟨cs, hcs, hbound⟩ := realize_all T inj W h (initial_mono r) (initial_concave r)
    (initial_nonneg r) (fun A hA => score_le_initial W A) (n+1) hobs js hjs
  refine ⟨cs, hcs.trans hlen, ?_⟩
  intro A hA
  let k := finrank K A
  have hb := hbound A hA
  change mean (coinSet cs.length) (coinWeight cs.length) T W (selected cs) A ≤ line r n k + ε
  change mean (coinSet cs.length) (coinWeight cs.length) T W (selected cs) A ≤ envelope h js k at hb
  apply hb.trans
  by_cases hk0 : k = 0
  · rw [envelope_fixed h js k (by intro hk; have := (hjs k hk).1; omega), hk0]
    simp [h, initial, line, hε]
  by_cases hkD : n+1 ≤ k
  · rw [envelope_fixed h js k (by intro hk; have := (hjs k hk).2; omega)]
    have hrr : r ≤ k := hr.trans hkD
    have hh : (r:ℚ) ≤ line r n k := by
      unfold line
      apply (le_div_iff₀ (by positivity : 0 < (n:ℚ)+1)).mpr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hkD
    have heq : h k = (r:ℚ) := by simp [h, initial, min_eq_left hrr]
    rw [heq]
    linarith
  · have hge' := envelope_ge_line h r n js hge hjs
    have hpoint := error_le_area (envelope h js) r n hge' k (by omega)
    have hpoint' := hpoint.trans (harea.trans hstep)
    unfold error at hpoint'
    linarith

/-- Reader entry: arbitrary positive rational epsilon. Actual fair coin
distribution on a common sequence of optional generators, no finite
generation hypothesis. D = n+1. -/
theorem uniform_epsilon (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) [FiniteDimensional K W]
    (n : ℕ) (hn : 0 < n) (hr : finrank K W ≤ n+1)
    (hobs : ∀ A : Submodule K V, FiniteDimensional K A → finrank K A < n+1 →
      (∀ i, A.map (T i) ≤ A) → W ⊓ A = ⊥)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ cs : List (Option I),
      ∀ A : Submodule K V, FiniteDimensional K A →
      mean (coinSet cs.length) (coinWeight cs.length) T W (selected cs) A ≤
        line (finrank K W) n (finrank K A) + ε := by
  let r := finrank K W
  have hge := initial_ge_line r n hr
  have ha := area_nonneg (initial r) r n hge
  obtain ⟨steps, hstep⟩ := exists_steps n hn _ ε ha hε
  obtain ⟨cs, _, hh⟩ := uniform_steps T inj W n hn hr hobs steps ε hε.le hstep
  exact ⟨cs, hh⟩


theorem exists_selected_low (S : Finset (List Bool)) (p : List Bool → ℚ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hnorm : ∑ x ∈ S, p x = 1)
    (T : I → V →ₗ[K] V) (W A : Submodule K V) (cs : List (Option I))
    (k : ℕ) (hmean : mean S p T W (selected cs) A < k) :
    ∃ bs ∈ S, score (W.map (word T (selected cs bs))) A < (k : ℚ) := by
  by_contra! hh
  have hge : (k : ℚ) ≤ mean S p T W (selected cs) A := by
    unfold mean
    calc
      (k : ℚ) = (∑ x ∈ S, p x) * k := by rw [hnorm, one_mul]
      _ = ∑ x ∈ S, p x * (k : ℚ) := Finset.sum_mul _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (hh x hx) (hp x hx)
  linarith

theorem sum_initial (r n : ℕ) (hr : r ≤ n+1) :
    ∑ j ∈ Finset.range n, initial r (j+1) =
      (r:ℚ)*n - (r:ℚ)*((r:ℚ)-1)/2 := by
  induction n with
  | zero =>
    have h : r = 0 ∨ r = 1 := by omega
    rcases h with rfl | rfl <;> norm_num
  | succ n ih =>
    by_cases hs : r ≤ n+1
    · rw [Finset.sum_range_succ, ih hs]
      unfold initial
      rw [min_eq_left hs]
      push_cast
      ring
    · have hrr : r = n+2 := by omega
      subst r
      have heq : ∑ j ∈ Finset.range (n+1), initial (n+2) (j+1) =
        ∑ j ∈ Finset.range (n+1), ((j:ℚ)+1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        unfold initial
        rw [min_eq_right (by omega : j+1 ≤ n+2)]
        push_cast
        rfl
      rw [heq, sum_indices]
      push_cast
      ring

theorem initial_area (r n : ℕ) (hr : r ≤ n+1) :
    area (error (initial r) r n) n = (r:ℚ)*((n:ℚ)+1-r)/2 := by
  unfold area error
  rw [Finset.sum_sub_distrib, sum_initial r n hr]
  have hline : ∑ j ∈ Finset.range n, line r n (j+1) = (r:ℚ)*n/2 := by
    unfold line
    push_cast
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_indices]
    field_simp
  rw [hline]
  ring

/-- Uniform choice below the ordinary obstacle threshold. Finite rational
step bound is exact: (1−1/K)^steps S₀ ≤ 1/(2D). -/
theorem avoid_steps (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) [FiniteDimensional K W]
    (hr : 0 < finrank K W) (s : ℕ) (hs : 0 < s)
    (hobs : ∀ A : Submodule K V, FiniteDimensional K A → finrank K A ≤ finrank K W*s →
      (∀ i, A.map (T i) ≤ A) → W ⊓ A = ⊥)
    (steps : ℕ)
    (hstep : factor (finrank K W*s)^steps *
      ((finrank K W:ℚ)*((finrank K W*s:ℕ)+1-(finrank K W:ℚ))/2) ≤
      1/(2*((finrank K W*s:ℕ)+1:ℚ))) :
    ∃ cs : List (Option I), cs.length = steps ∧
      ∀ A : Submodule K V, FiniteDimensional K A → finrank K A ≤ s →
      ∃ bs ∈ coinSet cs.length, W.map (word T (selected cs bs)) ⊓ A = ⊥ := by
  let r := finrank K W
  let n := r*s
  have hn : 0 < n := Nat.mul_pos hr hs
  have hrd : r ≤ n+1 := by
    dsimp [n]
    have hmul := Nat.mul_le_mul_left r (show 1 ≤ s by omega)
    simp only [Nat.mul_one] at hmul
    omega
  let ε : ℚ := 1/(2*((n:ℚ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hstep' : factor n ^ steps * area (error (initial r) r n) n ≤ ε := by
    rw [initial_area r n hrd]
    exact hstep
  obtain ⟨cs, hlen, hbound⟩ := uniform_steps T inj W n hn hrd
    (fun A hA hdim hinv => hobs A hA (by change finrank K A < finrank K W*s+1 at hdim; omega) hinv)
    steps ε hε.le hstep'
  refine ⟨cs, hlen, ?_⟩
  intro A hA hdim
  have hlim := hbound A hA
  have hline : line r n (finrank K A) ≤ (n:ℚ)/((n:ℚ)+1) := by
    unfold line
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hd : (finrank K A:ℚ) ≤ (s:ℚ) := by exact_mod_cast hdim
    have hh := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (r:ℚ))
    simpa [n, Nat.cast_mul] using hh
  have hlt : (n:ℚ)/((n:ℚ)+1)+ε < 1 := by
    unfold ε
    have hp : 0 < (n:ℚ)+1 := by positivity
    have hh : (n:ℚ)/((n:ℚ)+1)+1/(2*((n:ℚ)+1)) = ((n:ℚ)+1/2)/((n:ℚ)+1) := by
      field_simp
    rw [hh]
    exact (div_lt_one hp).mpr (by linarith)
  have havg : mean (coinSet cs.length) (coinWeight cs.length) T W (selected cs) A < (1:ℕ) := by
    push_cast
    linarith
  obtain ⟨bs, hbs, hscore⟩ := exists_selected_low _ _
    (coinWeight_nonneg _) (coinWeight_norm _) T W A cs 1 havg
  refine ⟨bs, hbs, ?_⟩
  have : finrank K (W.map (word T (selected cs bs)) ⊓ A : Submodule K V) < 1 := by
    unfold score at hscore
    exact_mod_cast hscore
  have hfin : FiniteDimensional K (W.map (word T (selected cs bs)) ⊓ A : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- The rs obstruction or a word avoiding E. No cardinal assumption on the
generator family. The positive dimensions only avoid the trivial zero cases. -/
theorem obstruction_or_avoid (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W E : Submodule K V) [FiniteDimensional K W] [FiniteDimensional K E]
    (hr : 0 < finrank K W) (hs : 0 < finrank K E) :
    (∃ A : Submodule K V, FiniteDimensional K A ∧ finrank K A ≤ finrank K W * finrank K E ∧
      (∀ i, A.map (T i) ≤ A) ∧ W ⊓ A ≠ ⊥) ∨
    ∃ w : List I, W.map (word T w) ⊓ E = ⊥ := by
  classical
  by_cases h : ∃ A : Submodule K V, FiniteDimensional K A ∧
    finrank K A ≤ finrank K W * finrank K E ∧ (∀ i, A.map (T i) ≤ A) ∧ W ⊓ A ≠ ⊥
  · exact Or.inl h
  refine Or.inr ?_
  let r := finrank K W
  let s := finrank K E
  let n := r*s
  have hn : 0 < n := Nat.mul_pos hr hs
  have hrd : r ≤ n+1 := by
    dsimp [n]
    have hmul := Nat.mul_le_mul_left r (show 1 ≤ s by omega)
    simp only [Nat.mul_one] at hmul
    omega
  have ha := area_nonneg (initial r) r n (initial_ge_line r n hrd)
  have hε : 0 < 1/(2*((n:ℚ)+1)) := by positivity
  obtain ⟨steps, hstep⟩ := exists_steps n hn _ _ ha hε
  rw [initial_area r n hrd] at hstep
  have hobs (A : Submodule K V) (hA : FiniteDimensional K A)
      (hd : finrank K A ≤ r*s) (hi : ∀ i, A.map (T i) ≤ A) : W ⊓ A = ⊥ := by
    by_contra hn
    exact h ⟨A, hA, hd, hi, hn⟩
  obtain ⟨cs, _, hu⟩ := avoid_steps T inj W hr s hs hobs steps hstep
  obtain ⟨bs, _, hbs⟩ := hu E inferInstance le_rfl
  exact ⟨selected cs bs, hbs⟩

end AdaptiveWords

end
