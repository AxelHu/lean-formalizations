import FiniteDescendants
import StoppedCover

/-!
Charge the failures of a list formed inside a child. The side
conditions state which leaves missed the list and how to read the
tested interval as a conditional tree. A start is charged at most k
in its conditional tree, regardless of the absolute mass of that
child. The second term is the entropy below the child.
-/

noncomputable section
namespace FlagRecovery.Cap
open Finset Real

variable {U D L : Type*} [Fintype U] [Fintype D] [Fintype L]

theorem Tree.expensive (T : Tree U D L) (pred : U → D)
    (E : Finset L) {f t : ℝ} (small : ∀ x ∈ E, T.q x ≤ exp (-f))
    (noise : 2 * ((∑ u, T.w u) * (Fintype.card D * exp (-t))) ≤
      f * (∑ x ∈ E, T.q x)) :
    entropy T.q ≤ 2*t * missed univ T.p T.w pred := by
  linarith only [T.light E f small, T.bound pred t,noise]

theorem Tree.fees (T : Tree U D L) (pred : U → D)
    (E : Finset L) {f t M k m P F : ℝ} (tp : 0 ≤ t) (mp : 0 ≤ m) (big : 0 ≤ M)
    (small : ∀ x ∈ E, T.q x ≤ exp (-f))
    (noise : 2 * ((∑ u, T.w u) * (Fintype.card D * exp (-t))) ≤
      f * (∑ x ∈ E, T.q x))
    (start : k ≤ M * (f * ∑ x ∈ E, T.q x))
    (payment : F ≤ m * (k + entropy T.q))
    (supply : m * missed univ T.p T.w pred ≤ P) :
    F ≤ ((M+1) * (2*t)) * P := by
  have h := start.trans (mul_le_mul_of_nonneg_left (T.light E f small) big)
  have b := T.expensive pred E small noise
  calc
    _ ≤ m * (k + entropy T.q) := payment
    _ ≤ m * ((M+1) * entropy T.q) := by
      apply mul_le_mul_of_nonneg_left _ mp
      linarith only [h]
    _ ≤ m * ((M+1) * (2*t * missed univ T.p T.w pred)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) mp
    _ = (M+1) * (2*t) * (m * missed univ T.p T.w pred) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left supply (by positivity)

variable {A S : Type*} [DecidableEq S] {V W : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (W a)]

theorem child_failures (clock : A → ℕ) (entry window : A → Finset S)
    (live : ∀ a, (window a).Nonempty)
    (adapted : ∀ a b, clock a ≤ clock b →
      ¬Disjoint (window a) (window b) → entry b ⊆ window a)
    (fee source : S → ℝ)
    (fp : ∀ z, 0 ≤ fee z) (sp : ∀ z, 0 ≤ source z)
    (s : Finset A) (T : ∀ a, Tree (V a) D (W a))
    (pred : ∀ a, V a → D) (E : ∀ a, Finset (W a)) (f m k : A → ℝ)
    {t M : ℝ} (tp : 0 ≤ t) (big : 0 ≤ M)
    (mp : ∀ a ∈ s, 0 ≤ m a)
    (small : ∀ a ∈ s, ∀ x ∈ E a, (T a).q x ≤ exp (-f a))
    (noise : ∀ a ∈ s, 2 * ((∑ u, (T a).w u) * (Fintype.card D * exp (-t))) ≤
      f a * (∑ x ∈ E a, (T a).q x))
    (start : ∀ a ∈ s, k a ≤ M * (f a * ∑ x ∈ E a, (T a).q x))
    (payment : ∀ a ∈ s, ∑ z ∈ window a, fee z ≤ m a * (k a + entropy (T a).q))
    (supply : ∀ a ∈ s,
      m a * missed univ (T a).p (T a).w (pred a) ≤ ∑ z ∈ window a, source z) :
    ∑ z ∈ s.biUnion entry, fee z ≤
      ((M+1) * (2*t)) * ∑ z ∈ s.biUnion window, source z := by
  rw [mul_sum]
  apply stopped clock entry window live adapted fee
    (fun z => ((M+1) * (2*t)) * source z) fp (fun z => mul_nonneg (by positivity) (sp z))
  intro a ha
  rw [← mul_sum]
  exact (T a).fees (pred a) (E a) tp (mp a ha) big (small a ha)
    (noise a ha) (start a ha) (payment a ha) (supply a ha)

end FlagRecovery.Cap
