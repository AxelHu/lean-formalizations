module
public import TriplePrice.SlopeSides
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace TriplePrice.Flags
open Module Submodule Finset

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]

namespace Degree
variable (D : Degree K W)


theorem extremes : (∃ u, D.step u = ⊥) ∧ (∃ u, D.step u = ⊤) := by
  let M := D.value (D.step 0)
  have ht (P : Submodule K W) : D.value P ≤ M := by
    simpa [score, M] using D.optimal 0 P
  have sz {P Q : Submodule K W} (h : P < Q) : size P + 1 ≤ size Q := by
    unfold size
    exact_mod_cast Nat.succ_le_of_lt (finrank_lt_finrank_of_lt h)
  constructor
  · let u := M - D.value ⊥ + 1
    have hu : 0 < u := by unfold u; linarith only [ht ⊥]
    refine ⟨u, ?_⟩
    by_contra h
    have hw := D.optimal u ⊥
    have hs := mul_le_mul_of_nonneg_left (sz (bot_lt_iff_ne_bot.mpr h)) hu.le
    unfold score at hw
    have hu' : u = M - D.value ⊥ + 1 := rfl
    linarith only [hu', hs, hw, ht (D.step u)]
  let u := D.value ⊤ - M - 1
  have hu : u < 0 := by unfold u; linarith only [ht ⊤]
  refine ⟨u, ?_⟩
  by_contra h
  have hw := D.optimal u ⊤
  have hs := mul_le_mul_of_nonpos_left (sz (lt_top_iff_ne_top.mpr h)) hu.le
  unfold score at hw
  have hu' : u = D.value ⊤ - M - 1 := rfl
  linarith only [hu', hs, hw, ht (D.step u)]

end Degree

/-- A decreasing, exhaustive, separated family with the closed-end convention. -/
structure Steps (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  atLevel : ℝ → Submodule K W
  anti : Antitone atLevel
  left : ∀ u, ∃ t < u, atLevel t = atLevel u
  high : ∃ u, atLevel u = ⊥
  low : ∃ u, atLevel u = ⊤

def Degree.steps (D : Degree K W) : Steps K W :=
  ⟨D.step, D.antitone_step, D.left, D.extremes.1, D.extremes.2⟩

namespace Steps
variable (F : Steps K W)

omit [FiniteDimensional K W] in
theorem nested : Nested (Set.range F.atLevel) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact (le_total u v).elim (fun h => Or.inr (F.anti h)) (fun h => Or.inl (F.anti h))

def label (x : W) := sSup {u | x ∈ F.atLevel u}

omit [FiniteDimensional K W] in
theorem mem_label {x : W} (hx : x ≠ 0) (u : ℝ) :
    x ∈ F.atLevel u ↔ u ≤ F.label x := by
  let S := {v | x ∈ F.atLevel v}
  obtain ⟨a, ha⟩ := F.high
  obtain ⟨b, hb⟩ := F.low
  have hS : S.Nonempty := ⟨b, by change x ∈ F.atLevel b; rw [hb]; exact mem_top⟩
  have hU : BddAbove S := by
    refine ⟨a, fun v hv => ?_⟩
    by_contra! h
    have hm := F.anti h.le hv
    rw [ha, mem_bot] at hm
    exact hx hm
  constructor
  · exact fun h => le_csSup hU (show u ∈ S from h)
  intro h
  obtain ⟨t, ht, he⟩ := F.left u
  obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup hS (lt_of_lt_of_le ht h)
  rw [← he]
  exact F.anti hv'.le hv

variable {J : Type*}

def Splits (B : Basis J K W) (a : J → ℝ) :=
  ∀ u y, y ∈ F.atLevel u ↔ ∀ j, B.repr y j ≠ 0 → u ≤ a j

omit [FiniteDimensional K W] in
theorem labelled (B : Basis J K W) (h : ∀ u, Adapted B (F.atLevel u)) :
    F.Splits B (fun i => F.label (B i)) := by
  intro u y
  rw [h u y]
  simp only [F.mem_label (B.ne_zero _)]

omit [FiniteDimensional K W] in
theorem reindex {B : Basis J K W} {a : J → ℝ} {I : Type*}
    (h : F.Splits B a) (p : I ≃ J) : F.Splits (B.reindex p.symm) (a ∘ p) := by
  intro u y
  rw [h u y]
  simp only [Basis.repr_reindex_apply, Equiv.symm_symm, Function.comp_apply]
  exact (p.forall_congr_right (q := fun j => B.repr y j ≠ 0 → u ≤ a j)).symm

theorem sorted (G : Steps K W) :
    ∃ (B : Basis (Fin (finrank K W)) K W) (a b : Fin (finrank K W) → ℝ),
      F.Splits B a ∧ G.Splits B b ∧ Monotone (fun j => b j - a j) := by
  obtain ⟨B, hB⟩ := common_basis F.nested G.nested
  have hf := F.labelled B fun u => hB _ (Or.inl ⟨u,rfl⟩)
  have hg := G.labelled B fun u => hB _ (Or.inr ⟨u,rfl⟩)
  let d := fun j => G.label (B j) - F.label (B j)
  exact ⟨_, _, _, F.reindex hf (Tuple.sort d), G.reindex hg (Tuple.sort d), Tuple.monotone_sort d⟩

end Steps
end TriplePrice.Flags
