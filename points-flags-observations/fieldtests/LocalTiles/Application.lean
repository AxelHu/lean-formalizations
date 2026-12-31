import LocalTiles.Scanning
import LocalTiles.Margins
import LocalTiles.Reconstruction

/-! # Actual diagonal ratios suffice for the list estimate -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Application

variable {Ω E J : Type*}
    {d k : ℕ} {X F : Ω → Frame d} {B : Set Ω} {v : Ω → E}
    {P : E → Frame d} {a : E → Block d}
    {l : Ω → J} {g : E → J → Frame d}
    {s t u w : Block d} {C H A δ : ℝ}
    {z : Ω → Fin k → ℝ} {r : Fin k → ℝ}

variable {q : Block d} {α : ℝ}
open ChartMove

variable {m η σ τ χ ε : ℝ}

structure Gaps (w s u q : Block d) (η σ τ m : ℝ) : Prop where
  anchor : Fading (relative_width s w) (relativeGap η σ m)
  fine : Gap u s (relativeGap η τ m)
  other : Gap u q (4*exp (η*m))

variable [Fintype J] [Nonempty J]

theorem covered (S : SectionList d k)
    (hh : Room d (Fintype.card J) k η σ τ χ ε m)
    (hs : Gaps w s u q η σ τ m)
    (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) (exp (η*m)))
    (ha : ∀ x ∈ B, shortWidth (a (v x)) = w)
    (hr : ∀ i, exp (-χ*m) ≤ r i) :
    MeshCounts.On B v (pair (report X s) (report X u))
      (LocalTiles.group v P a g l X F q (relative_width s w) S r) (ε*m) := by
  have h₁ : ∀ x ∈ B, Aligned (a (v x)) s w 2 := by
    intro x hx
    rw [← ha x hx]
    exact aligned _ _
  have ht : Shrinks (relative_width s w) := fun i j hij ↦ (hs.anchor i j hij).trans hh.shrink
  exact enlarge (precise S h h₁ ht (exp_pos _).le (by norm_num)
    hs.fine (by unfold relativeGap; positivity) hs.other (by positivity)
    hs.anchor (by unfold relativeGap; positivity) hh.anchor
    (fun i ↦ (exp_pos _).trans_le (hr i)) (fun i ↦ hh.read.trans_le (hr i))) hh.cost

lemma later {b : ℕ → Block d} {ρ η m : ℝ} {i j : ℕ} (hij : i ≤ j)
    (hs : FlagWindows.envelope b ρ (η*m) j) (hg : σ*m ≤ ρ*((j:ℝ)-i)) :
    Gap (shortWidth (b j)) (shortWidth (b i)) (relativeGap η σ m) := by
  have ha := FlagWindows.chain (rounding (dyadic_round (b j))).2 (hs _ hij) (by norm_num)
  have hb := FlagWindows.chain ha (rounding (dyadic_round (b i))).1 (by positivity)
  intro p q hp
  rw [shortWidth,shortWidth,FlagWindows.same_width,FlagWindows.same_width]
  apply (hb _ _ hp).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold relativeGap
  linarith only [exp_le_exp.mpr (sub_le_sub_left hg (η*m))]

lemma shrinks_between (h : Gap s w δ) : Fading (relative_width s w) δ := by
  intro i j hij
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (root_ne w i j))
  rw [← abs_mul,column_width,mul_comm]
  exact h i j hij

theorem actual_gaps {b : ℕ → Block d} {ρ : ℝ} {i t u h : ℕ}
    (hi : i ≤ t) (ht : t ≤ u) (hh : h ≤ u)
    (hs : FlagWindows.envelope b ρ (η*m) t) (hu : FlagWindows.envelope b ρ (η*m) u)
    (hρ : 0 ≤ ρ) (h₁ : σ*m ≤ ρ*((t:ℝ)-i)) (h₂ : τ*m ≤ ρ*((u:ℝ)-t)) :
    Gaps (shortWidth (b i)) (shortWidth (b t)) (shortWidth (b u)) (shortWidth (b h))
      η σ τ m := by
  refine ⟨shrinks_between (later hi hs h₁),later ht hu h₂,?_⟩
  intro p j hj
  rw [shortWidth,shortWidth,FlagWindows.same_width,FlagWindows.same_width]
  exact FlagWindows.to_coarse hu hρ hh p j hj

end Application

end LocalTiles
end
