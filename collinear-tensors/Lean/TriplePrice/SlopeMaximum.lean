module
public import TriplePrice.CommonFlags
public import TriplePrice.InitialWindow
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Slope flags by a variational construction

Only supermodularity and existence of degree maximizers at fixed dimension
enter. They apply to the actual adelic degree by determinant contractivity
and height finiteness. The first hypothesis is also used on arbitrary
pairs of subspaces, not just the steps.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

structure Degree (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  value : Submodule K W → ℝ
  join : ∀ P Q, value P + value Q ≤ value (P ⊔ Q) + value (P ⊓ Q)
  attains : ∀ n : ℕ, (∃ P : Submodule K W, finrank K P = n) →
    ∃ Q : Submodule K W, finrank K Q = n ∧
      ∀ P : Submodule K W, finrank K P = n → value P ≤ value Q

def size (P : Submodule K W) : ℝ := finrank K P

namespace Degree
variable (D : Degree K W)

def score (u : ℝ) (P : Submodule K W) := D.value P - u * size P
def Wins (u : ℝ) (P : Submodule K W) := ∀ Q, D.score u Q ≤ D.score u P

theorem supermod (u : ℝ) (P Q : Submodule K W) :
    D.score u P + D.score u Q ≤ D.score u (P ⊔ Q) + D.score u (P ⊓ Q) := by
  have h : size (P ⊔ Q) + size (P ⊓ Q) = size P + size Q := by
    unfold size
    exact_mod_cast finrank_sup_add_finrank_inf_eq P Q
  unfold score
  linarith only [D.join P Q, congrArg (fun x : ℝ => u * x) h]

theorem candidates :
    ∃ C : Fin (finrank K W + 1) → Submodule K W, ∀ P : Submodule K W,
      ∃ i, size (C i) = size P ∧ D.value P ≤ D.value (C i) := by
  classical
  have h (i : Fin (finrank K W + 1)) :
      ∃ Q : Submodule K W, ∀ P : Submodule K W, finrank K P = i.val →
        size Q = size P ∧ D.value P ≤ D.value Q := by
    by_cases hn : ∃ P : Submodule K W, finrank K P = i.val
    · obtain ⟨Q, hQ, h⟩ := D.attains _ hn
      exact ⟨Q, fun P hP => ⟨by simp [size, hP, hQ], h P hP⟩⟩
    exact ⟨⊥, fun P hP => (hn ⟨P, hP⟩).elim⟩
  choose C hc using h
  exact ⟨C, fun P => ⟨⟨finrank K P, Nat.lt_succ_of_le (finrank_le P)⟩, hc _ _ rfl⟩⟩

theorem wins_exists (u : ℝ) : ∃ P, D.Wins u P := by
  obtain ⟨C, hc⟩ := D.candidates
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => D.score u (C i)) univ_nonempty
  refine ⟨C i, ?_⟩
  intro P
  obtain ⟨j, hs, hd⟩ := hc P
  refine le_trans ?_ (hi j (mem_univ j))
  unfold score
  rw [hs]
  exact sub_le_sub hd le_rfl

theorem greatest (u : ℝ) : ∃ P, D.Wins u P ∧ ∀ Q, D.Wins u Q → Q ≤ P := by
  obtain ⟨P, hp, hm⟩ := wellFounded_gt.has_min {P | D.Wins u P} (D.wins_exists u)
  change D.Wins u P at hp
  refine ⟨P, hp, ?_⟩
  intro Q hq
  have h : D.Wins u (P ⊔ Q) := by
    intro X
    linarith only [D.supermod u P Q, hp X, hq (P ⊓ Q)]
  by_contra h'
  exact hm _ h (lt_of_le_not_ge le_sup_left (fun hu => h' (le_trans le_sup_right hu)))

def step (u : ℝ) := (D.greatest u).choose

theorem optimal (u : ℝ) : D.Wins u (D.step u) := (D.greatest u).choose_spec.1

theorem largest (u : ℝ) {P : Submodule K W} (hp : D.Wins u P) : P ≤ D.step u :=
  (D.greatest u).choose_spec.2 P hp

theorem antitone_step : Antitone D.step := by
  intro u v huv
  let P := D.step u
  let Q := D.step v
  have hs : size (P ⊓ Q) ≤ size Q := by
    unfold size
    exact_mod_cast finrank_mono inf_le_right
  have h : D.score u (P ⊓ Q) ≤ D.score u Q := by
    have hh : D.score v (P ⊓ Q) ≤ D.score v Q := D.optimal v _
    unfold score at hh ⊢
    linarith only [hh, mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hs)]
  apply le_trans (show Q ≤ P ⊔ Q from le_sup_right)
  apply D.largest u
  intro X
  have hx : D.score u X ≤ D.score u P := D.optimal u _
  linarith only [hx, h, D.supermod u P Q]

end Degree
end TriplePrice.Flags
