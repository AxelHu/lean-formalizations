module
public import AdaptiveWords.Step
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section


open Module
open scoped BigOperators
namespace AdaptiveWords
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Prefixing a fair coin to each index, not necessarily to the word. -/
def nextSet (S : Finset (List Bool)) : Finset (List Bool) :=
  (S.image (List.cons false)) ∪ (S.image (List.cons true))

def nextWeight (p : List Bool → ℚ) (x : List Bool) : ℚ := p x.tail / 2

def selected (cs : List (Option I)) (bs : List Bool) : List I :=
  match cs, bs with
  | c :: cs, true :: bs => appendChoice c (selected cs bs)
  | _ :: cs, false :: bs => selected cs bs
  | _, _ => []

theorem nextSet_sum (S : Finset (List Bool)) (g : List Bool → ℚ) :
    ∑ x ∈ nextSet S, g x =
      (∑ x ∈ S, g (false :: x)) + (∑ x ∈ S, g (true :: x)) := by
  classical
  unfold nextSet
  rw [Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_image]
    · intro a _ b _ h; simpa using h
    · intro a _ b _ h; simpa using h
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    rw [← ha] at hb
    simp at hb

theorem nextWeight_nonneg (S : Finset (List Bool)) (p : List Bool → ℚ)
    (hp : ∀ x ∈ S, 0 ≤ p x) :
    ∀ x ∈ nextSet S, 0 ≤ nextWeight p x := by
  intro x hx
  unfold nextSet at hx
  rcases Finset.mem_union.mp hx with ha | ha
  all_goals
    obtain ⟨a, hmem, rfl⟩ := Finset.mem_image.mp ha
    unfold nextWeight
    simp only [List.tail_cons]
    exact div_nonneg (hp a hmem) (by norm_num)

theorem nextWeight_norm (S : Finset (List Bool)) (p : List Bool → ℚ)
    (hp : ∑ x ∈ S, p x = 1) :
    ∑ x ∈ nextSet S, nextWeight p x = 1 := by
  rw [nextSet_sum]
  simp only [nextWeight, List.tail_cons, ← Finset.sum_div, hp]
  norm_num

theorem mean_next (S : Finset (List Bool)) (p : List Bool → ℚ)
    (T : I → V →ₗ[K] V) (W : Submodule K V) (cs : List (Option I))
    (c : Option I) (A : Submodule K V) :
    mean (nextSet S) (nextWeight p) T W (selected (c :: cs)) A =
      nextMean S p T W (selected cs) c A := by
  unfold mean nextMean
  rw [nextSet_sum]
  simp only [selected, nextWeight, List.tail_cons]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  unfold mean
  ring

theorem selected_length (cs : List (Option I)) (bs : List Bool) :
    (selected cs bs).length ≤ cs.length := by
  induction cs generalizing bs with
  | nil => simp [selected]
  | cons c cs ih =>
    cases bs with
    | nil => simp [selected]
    | cons b bs =>
      cases b
      · simpa [selected] using (ih bs).trans (Nat.le_succ _)
      · have hlen := ih bs
        cases c <;> simp [selected, appendChoice] <;> omega

/-- An envelope update at one rank. -/
def changeRank (h : ℕ → ℚ) (j : ℕ) : ℕ → ℚ :=
  fun k => if k = j then (h (j-1) + h (j+1)) / 2 else h k

theorem concave_local (h : ℕ → ℚ) (hc : ∀ n, h (n+2) - h (n+1) ≤ h (n+1) - h n) :
    DiscreteConcave h := by
  intro a b hab
  induction b with
  | zero => have : a = 0 := by omega
            subst a; rfl
  | succ b ih =>
    by_cases heq : a = b+1
    · subst a; rfl
    exact (hc b).trans (ih (by omega))

theorem changeRank_mono (h : ℕ → ℚ) (hm : Monotone h)
    (j : ℕ) (hj : 0 < j) : Monotone (changeRank h j) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h1 : n = j
  · subst n
    simp [changeRank]
    have hh := hm (show j-1 ≤ j+1 by omega)
    linarith
  by_cases h2 : n+1 = j
  · simp only [changeRank, ite_eq_right h1, ite_eq_left h2]
    have eq : j-1 = n := by omega
    rw [eq]
    have hh := hm (show n ≤ j+1 by omega)
    linarith
  · simp only [changeRank, ite_eq_right h1, ite_eq_right h2]
    exact hm (Nat.le_succ _)

theorem changeRank_concave (h : ℕ → ℚ) (hc : DiscreteConcave h)
    (j : ℕ) (hj : 0 < j) : DiscreteConcave (changeRank h j) := by
  apply concave_local
  intro n
  have hh := hc n (n+1) (by omega)
  have dec : (h (j-1) + h (j+1)) / 2 ≤ h j := by
    have hs := hc (j-1) j (by omega)
    have eq : j-1+1 = j := by omega
    rw [eq] at hs
    linarith
  by_cases h1 : n = j
  · subst n
    simp [changeRank]
    rw [Nat.add_assoc] at hh
    linarith
  by_cases h2 : n+1 = j
  · simp only [changeRank, ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega : n+2 ≠ j)]
    have eq1 : j-1 = n := by omega
    have eq2 : j+1 = n+2 := by omega
    rw [eq1, eq2]
    linarith
  by_cases h3 : n+2 = j
  · simp only [changeRank, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    rw [← h3] at dec ⊢
    rw [Nat.add_assoc] at hh
    linarith
  · simp only [changeRank, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rw [Nat.add_assoc] at hh
    linarith

/-- A finite sequence of rank updates, each realized by single, optional
generators, with a common word distribution for every test space. -/
theorem realize_schedule (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) (h : ℕ → ℚ) (hm : Monotone h) (hc : DiscreteConcave h)
    (S : Finset (List Bool)) (p : List Bool → ℚ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hnorm : ∑ x ∈ S, p x = 1)
    (cs : List (Option I)) (hb : ∀ A : Submodule K V, FiniteDimensional K A →
      mean S p T W (selected cs) A ≤ h (finrank K A))
    (j : ℕ) (_hj : 0 < j)
    (hinv : ∀ A : Submodule K V, FiniteDimensional K A → finrank K A = j →
      (∀ i, A.map (T i) ≤ A) → score W A ≤ (h (j-1)+h (j+1))/2) :
    ∃ c : Option I, ∀ A : Submodule K V, FiniteDimensional K A →
      mean (nextSet S) (nextWeight p) T W (selected (c :: cs)) A ≤
        changeRank h j (finrank K A) := by
  obtain ⟨c, hc⟩ := adaptive_step S p hp hnorm T inj W (selected cs) h hm hc hb j
    ((h (j-1)+h (j+1))/2) (by ring_nf; exact le_rfl) hinv
  refine ⟨c, ?_⟩
  intro A hA
  rw [mean_next]
  by_cases hh : finrank K A = j
  · simpa only [changeRank, ite_eq_left hh] using (hc A hA).2 hh
  · simpa only [changeRank, ite_eq_right hh] using (hc A hA).1


def coinSet : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => nextSet (coinSet n)

def coinWeight : ℕ → List Bool → ℚ
  | 0 => fun _ => 1
  | n+1 => nextWeight (coinWeight n)

theorem coinWeight_nonneg (n : ℕ) :
    ∀ x ∈ coinSet n, 0 ≤ coinWeight n x := by
  induction n with
  | zero => simp [coinWeight]
  | succ n ih => exact nextWeight_nonneg _ _ ih

theorem coinWeight_norm (n : ℕ) :
    ∑ x ∈ coinSet n, coinWeight n x = 1 := by
  induction n with
  | zero => simp [coinWeight, coinSet]
  | succ n ih => exact nextWeight_norm _ _ ih

def envelope (h : ℕ → ℚ) : List ℕ → ℕ → ℚ
  | [] => h
  | j :: js => changeRank (envelope h js) j

theorem envelope_mono (h : ℕ → ℚ) (hm : Monotone h) (js : List ℕ)
    (hjs : ∀ j ∈ js, 0 < j) : Monotone (envelope h js) := by
  induction js with
  | nil => exact hm
  | cons j js ih =>
    exact changeRank_mono _ (ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk)))
      j (hjs j (List.mem_cons_self ..))

theorem envelope_concave (h : ℕ → ℚ) (hc : DiscreteConcave h) (js : List ℕ)
    (hjs : ∀ j ∈ js, 0 < j) : DiscreteConcave (envelope h js) := by
  induction js with
  | nil => exact hc
  | cons j js ih =>
    exact changeRank_concave _ (ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk)))
      j (hjs j (List.mem_cons_self ..))

theorem envelope_nonneg (h : ℕ → ℚ) (hn : ∀ k, 0 ≤ h k) (js : List ℕ) :
    ∀ k, 0 ≤ envelope h js k := by
  induction js with
  | nil => exact hn
  | cons j js ih =>
    intro k
    simp only [envelope, changeRank]
    split
    · exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
    · exact ih k

theorem envelope_fixed (h : ℕ → ℚ) (js : List ℕ) (k : ℕ) (hk : k ∉ js) :
    envelope h js k = h k := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have ne : k ≠ j := fun e => hk (e ▸ List.mem_cons_self ..)
    simp only [envelope, changeRank, ite_eq_right ne]
    exact ih (fun hmem => hk (List.mem_cons_of_mem _ hmem))

/-- Any finite list of prescribed rank updates is realized by a common
sequence of optional generators of exactly the same number of positions.
All tests are quantified only after the choice of the entire sequence. -/
theorem realize_all (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) (h : ℕ → ℚ) (hm : Monotone h) (hc : DiscreteConcave h)
    (hn : ∀ k, 0 ≤ h k)
    (hb : ∀ A : Submodule K V, FiniteDimensional K A →
      score W A ≤ h (finrank K A))
    (D : ℕ) (hobs : ∀ A : Submodule K V, FiniteDimensional K A → finrank K A < D →
      (∀ i, A.map (T i) ≤ A) → W ⊓ A = ⊥)
    (js : List ℕ) (hjs : ∀ j ∈ js, 0 < j ∧ j < D) :
    ∃ cs : List (Option I), cs.length = js.length ∧
      ∀ A : Submodule K V, FiniteDimensional K A →
      mean (coinSet cs.length) (coinWeight cs.length) T W (selected cs) A ≤
        envelope h js (finrank K A) := by
  induction js with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro A hA
    simpa [coinSet, coinWeight, mean, selected, word, envelope] using hb A hA
  | cons j js ih =>
    have tail (k : ℕ) (hk : k ∈ js) := hjs k (List.mem_cons_of_mem _ hk)
    obtain ⟨cs, hlen, hbound⟩ := ih tail
    have hp := hjs j (List.mem_cons_self ..)
    have hmono := envelope_mono h hm js (fun k hk => (tail k hk).1)
    have hconc := envelope_concave h hc js (fun k hk => (tail k hk).1)
    have hnn := envelope_nonneg h hn js
    have hi (A : Submodule K V) (hA : FiniteDimensional K A)
        (hjA : finrank K A = j) (hinv : ∀ i, A.map (T i) ≤ A) :
        score W A ≤ (envelope h js (j-1) + envelope h js (j+1))/2 := by
      unfold score
      rw [hobs A hA (hjA ▸ hp.2) hinv, finrank_bot]
      exact div_nonneg (add_nonneg (hnn _) (hnn _)) (by norm_num)
    obtain ⟨c, hnew⟩ := realize_schedule T inj W (envelope h js) hmono hconc
      (coinSet cs.length) (coinWeight cs.length) (coinWeight_nonneg _) (coinWeight_norm _)
      cs hbound j hp.1 hi
    refine ⟨c :: cs, by simp [hlen], ?_⟩
    exact hnew

/-- The weighted average below k forces a word below k. No numerical
rounding or limit operation is hidden here. -/
theorem low_score_word (S : Finset (List Bool)) (p : List Bool → ℚ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hnorm : ∑ x ∈ S, p x = 1)
    (T : I → V →ₗ[K] V) (W A : Submodule K V) (cs : List (Option I))
    (k : ℕ) (hmean : mean S p T W (selected cs) A < k) :
    ∃ w : List I, w.length ≤ cs.length ∧
      finrank K (W.map (word T w) ⊓ A : Submodule K V) < k := by
  by_contra! hh
  have hge : (k : ℚ) ≤ mean S p T W (selected cs) A := by
    unfold mean
    calc
      (k : ℚ) = (∑ x ∈ S, p x) * k := by rw [hnorm, one_mul]
      _ = ∑ x ∈ S, p x * (k : ℚ) := Finset.sum_mul _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (hp x hx)
        have h := hh (selected cs x) (selected_length cs x)
        unfold score
        exact_mod_cast h
  exact (not_le_of_gt hmean) hge

end AdaptiveWords

end
