module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


open Module
open scoped BigOperators

namespace AdaptiveWords

variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def score (J A : Submodule K V) : ℚ :=
  finrank K (J ⊓ A : Submodule K V)

theorem score_super (J A B : Submodule K V) [FiniteDimensional K A]
    [FiniteDimensional K B] :
    score J A + score J B ≤ score J (A ⊓ B) + score J (A ⊔ B) := by
  let : FiniteDimensional K (J ⊓ A : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  let : FiniteDimensional K (J ⊓ B : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  let : FiniteDimensional K (J ⊓ (A ⊔ B) : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have h := Submodule.finrank_sup_add_finrank_inf_eq (J ⊓ A) (J ⊓ B)
  have le : (J ⊓ A) ⊔ (J ⊓ B) ≤ J ⊓ (A ⊔ B) :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have hh := Submodule.finrank_mono le
  have eq : (J ⊓ A) ⊓ (J ⊓ B) = J ⊓ (A ⊓ B) := by ac_rfl
  rw [eq] at h
  unfold score
  exact_mod_cast (show finrank K (J ⊓ A : Submodule K V) +
    finrank K (J ⊓ B : Submodule K V) ≤
    finrank K (J ⊓ (A ⊓ B) : Submodule K V) +
    finrank K (J ⊓ (A ⊔ B) : Submodule K V) by omega)

theorem score_map (J A : Submodule K V) (T : V →ₗ[K] V)
    (hT : Function.Injective T) :
    score (J.map T) A = score J (A.comap T) := by
  unfold score
  rw [Submodule.map_inf_eq_map_inf_comap]
  rw [← (Submodule.equivMapOfInjective T hT (J ⊓ A.comap T)).finrank_eq]

theorem comap_finite (A : Submodule K V) [FiniteDimensional K A]
    (T : V →ₗ[K] V) (hT : Function.Injective T) :
    FiniteDimensional K (A.comap T) := by
  let : FiniteDimensional K T.ker := by
    rw [LinearMap.ker_eq_bot.mpr hT]
    infer_instance
  infer_instance

theorem comap_rank_le (A : Submodule K V) [FiniteDimensional K A]
    (T : V →ₗ[K] V) (hT : Function.Injective T) :
    finrank K (A.comap T) ≤ finrank K A := by
  rw [(Submodule.equivMapOfInjective T hT (A.comap T)).finrank_eq]
  exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)

theorem comap_eq_of_invariant (A : Submodule K V) [FiniteDimensional K A]
    (T : V →ₗ[K] V) (hT : Function.Injective T) (hinv : A.map T ≤ A) :
    A.comap T = A := by
  have eq : A.map T = A := Submodule.eq_of_le_of_finrank_eq hinv
    (Submodule.equivMapOfInjective T hT A).finrank_eq.symm
  conv_lhs => rw [← eq]
  exact Submodule.comap_map_eq_of_injective hT A

def word (T : I → V →ₗ[K] V) : List I → V →ₗ[K] V
  | [] => LinearMap.id
  | i :: w => (T i).comp (word T w)

theorem word_injective (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (l : List I) : Function.Injective (word T l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih => exact (inj i).comp ih

theorem word_invariant (T : I → V →ₗ[K] V) (A : Submodule K V)
    (hinv : ∀ i, A.map (T i) ≤ A) (l : List I) :
    A.map (word T l) ≤ A := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    simp only [word, Submodule.map_comp]
    exact (Submodule.map_mono ih).trans (hinv i)

noncomputable def mean (S : Finset X) (p : X → ℚ)
    (T : I → V →ₗ[K] V) (W : Submodule K V) (l : X → List I)
    (A : Submodule K V) : ℚ :=
  ∑ x ∈ S, p x * score (W.map (word T (l x))) A

theorem mean_super (S : Finset X) (p : X → ℚ) (hp : ∀ x ∈ S, 0 ≤ p x)
    (T : I → V →ₗ[K] V) (W : Submodule K V) (l : X → List I)
    (A B : Submodule K V) [FiniteDimensional K A] [FiniteDimensional K B] :
    mean S p T W l A + mean S p T W l B ≤
    mean S p T W l (A ⊓ B) + mean S p T W l (A ⊔ B) := by
  unfold mean
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have hh := mul_le_mul_of_nonneg_left
    (score_super (W.map (word T (l x))) A B) (hp x hx)
  simpa only [mul_add] using hh

theorem mean_invariant (S : Finset X) (p : X → ℚ) (hp : ∑ x ∈ S, p x = 1)
    (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W A : Submodule K V) [FiniteDimensional K A] (l : X → List I)
    (hinv : ∀ i, A.map (T i) ≤ A) : mean S p T W l A = score W A := by
  unfold mean
  have eq (x : X) : score (W.map (word T (l x))) A = score W A := by
    rw [score_map W A _ (word_injective T inj _),
      comap_eq_of_invariant A _ (word_injective T inj _) (word_invariant T A hinv _)]
  simp_rw [eq, ← Finset.sum_mul, hp, one_mul]


/-- Discrete concavity on the whole nonnegative integer line. Constant
extension beyond a truncation is therefore included, not an extra extrapolation. -/
def DiscreteConcave (h : ℕ → ℚ) : Prop :=
  ∀ a b : ℕ, a ≤ b → h (b+1) - h b ≤ h (a+1) - h a

theorem symmetric_bound (h : ℕ → ℚ) (hc : DiscreteConcave h)
    (j u : ℕ) (hu : 1 ≤ u) (hj : u ≤ j) :
    h (j-u) + h (j+u) ≤ h (j-1) + h (j+1) := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases hzero : u = 0
    · subst u
      simp
    have step := hc (j-(u+1)) (j+u) (by omega)
    have key : j-(u+1)+1 = j-u := by omega
    rw [key, Nat.add_assoc] at step
    have prev := ih (by omega) (by omega)
    linarith

theorem intersection_rank_lt (A B : Submodule K V) [FiniteDimensional K A]
    [FiniteDimensional K B] (hle : finrank K B ≤ finrank K A) (hne : A ≠ B) :
    finrank K (A ⊓ B : Submodule K V) < finrank K A := by
  have hmono := Submodule.finrank_mono (show A ⊓ B ≤ A from inf_le_left)
  by_contra hn
  have heq : A ⊓ B = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have hab : A ≤ B := by rw [← heq]; exact inf_le_right
  exact hne (Submodule.eq_of_le_of_finrank_eq hab
    (le_antisymm (Submodule.finrank_mono hab) hle))

theorem mean_pair_bound (S : Finset X) (p : X → ℚ) (hp : ∀ x ∈ S, 0 ≤ p x)
    (T : I → V →ₗ[K] V) (W : Submodule K V) (l : X → List I)
    (h : ℕ → ℚ) (hm : Monotone h) (hc : DiscreteConcave h)
    (hb : ∀ A : Submodule K V, FiniteDimensional K A →
      mean S p T W l A ≤ h (finrank K A))
    (A B : Submodule K V) [FiniteDimensional K A] [FiniteDimensional K B]
    (hle : finrank K B ≤ finrank K A) (hne : A ≠ B) :
    mean S p T W l A + mean S p T W l B ≤
      h (finrank K A - 1) + h (finrank K A + 1) := by
  let j := finrank K A
  let k := finrank K (A ⊓ B : Submodule K V)
  let u := j-k
  have hk : k < j := intersection_rank_lt A B hle hne
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hs : finrank K (A ⊔ B : Submodule K V) ≤ j+u := by
    dsimp [u, j, k]
    omega
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hj : u ≤ j := Nat.sub_le _ _
  have eq : j-u = k := by dsimp [u]; omega
  have bound := symmetric_bound h hc j u hu hj
  rw [eq] at bound
  have hsuper := mean_super S p hp T W l A B
  have hb1 := hb (A ⊓ B) (Submodule.finiteDimensional_of_le inf_le_left)
  have hb2 := hb (A ⊔ B) inferInstance
  have hmono := hm hs
  change mean S p T W l A + mean S p T W l B ≤ h (j-1) + h (j+1)
  change mean S p T W l (A ⊓ B) ≤ h k at hb1
  linarith

/-- One optional generator; the identity corresponds to none. -/
def appendChoice (c : Option I) (l : List I) : List I :=
  match c with
  | none => l
  | some i => i :: l

/-- Actual average after adding an independent Bernoulli(1/2) prefix. The same
option and distribution are used for all test spaces. -/
noncomputable def nextMean (S : Finset X) (p : X → ℚ)
    (T : I → V →ₗ[K] V) (W : Submodule K V) (l : X → List I)
    (c : Option I) (A : Submodule K V) : ℚ :=
  (mean S p T W l A + mean S p T W (fun x => appendChoice c (l x)) A) / 2

theorem nextMean_some (S : Finset X) (p : X → ℚ)
    (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) (l : X → List I) (i : I) (A : Submodule K V) :
    nextMean S p T W l (some i) A =
    (mean S p T W l A + mean S p T W l (A.comap (T i))) / 2 := by
  unfold nextMean
  congr 2
  unfold mean
  apply Finset.sum_congr rfl
  intro x hx
  simp only [appendChoice, word, Submodule.map_comp, score_map _ _ _ (inj i)]

/-- The one-step bound, including invariant obstructions. The premise says
only that invariant j-spaces have intersection score ≤ the chosen threshold.
The threshold may exceed the neighbor average. -/
theorem adaptive_step (S : Finset X) (p : X → ℚ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hnorm : ∑ x ∈ S, p x = 1)
    (T : I → V →ₗ[K] V) (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) (l : X → List I)
    (h : ℕ → ℚ) (hm : Monotone h) (hc : DiscreteConcave h)
    (hb : ∀ A : Submodule K V, FiniteDimensional K A →
      mean S p T W l A ≤ h (finrank K A))
    (j : ℕ) (b : ℚ) (hbavg : h (j-1) + h (j+1) ≤ 2*b)
    (hinv : ∀ A : Submodule K V, FiniteDimensional K A → finrank K A = j →
      (∀ i, A.map (T i) ≤ A) → score W A ≤ b) :
    ∃ c : Option I, ∀ A : Submodule K V, FiniteDimensional K A →
      nextMean S p T W l c A ≤ h (finrank K A) ∧
      (finrank K A = j → nextMean S p T W l c A ≤ b) := by
  classical
  by_cases hex : ∃ B : Submodule K V, FiniteDimensional K B ∧
    finrank K B = j ∧ b < mean S p T W l B
  · obtain ⟨B, hB, hjB, hbad⟩ := hex
    have hmove : ∃ i, ¬ B.map (T i) ≤ B := by
      by_contra! hs
      have heq := mean_invariant S p hnorm T inj W B l hs
      have hlim := hinv B hB hjB hs
      linarith
    obtain ⟨i, hi⟩ := hmove
    refine ⟨some i, ?_⟩
    intro A hA
    let C := A.comap (T i)
    have hC : FiniteDimensional K C := comap_finite A _ (inj i)
    have hle : finrank K C ≤ finrank K A := comap_rank_le A _ (inj i)
    rw [nextMean_some S p T inj]
    change (mean S p T W l A + mean S p T W l C) / 2 ≤ _ ∧ _
    have hAub := hb A hA
    have hCub := (hb C hC).trans (hm hle)
    refine ⟨by linarith, ?_⟩
    intro hjA
    change (mean S p T W l A + mean S p T W l C) / 2 ≤ b
    by_cases heq : A = C
    · have hAB : A ≠ B := by
        intro hab
        have heq1 : A = A.comap (T i) := heq
        rw [hab] at heq1
        exact hi (Submodule.map_le_iff_le_comap.mpr heq1.le)
      have hpair := mean_pair_bound S p hp T W l h hm hc hb A B
        (by omega) hAB
      rw [hjA] at hpair
      have h1 : mean S p T W l A ≤ b := by linarith
      rw [← heq]
      linarith
    · have hpair := mean_pair_bound S p hp T W l h hm hc hb A C hle heq
      rw [hjA] at hpair
      linarith
  · refine ⟨none, ?_⟩
    intro A hA
    have heq : nextMean S p T W l none A = mean S p T W l A := by
      unfold nextMean appendChoice
      linarith
    rw [heq]
    refine ⟨hb A hA, ?_⟩
    intro hjA
    by_contra! hh
    exact hex ⟨A, hA, hjA, hh⟩

end AdaptiveWords

end
