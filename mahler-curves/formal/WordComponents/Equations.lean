import WordComponents.PairWords
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-! Simultaneous word equations through an arbitrary set having infinitely
many different first coordinates. -/

noncomputable section
namespace WordComponents
open Polynomial Filter
open scoped Polynomial Topology
variable {Z : Region} {n : ℕ}

/-- A pair may be identical in intermediate constructions. -/
structure Eqn where
  n : ℕ
  u : PairWord n
  v : PairWord n

def Eqn.atPoint (e : Eqn) (x y : ℝ) := readAt x y e.u - readAt x y e.v

def Eqn.A (e : Eqn) := (bitsPoly e.u.1 - bitsPoly e.v.1).map (algebraMap ℤ ℝ)
def Eqn.B (e : Eqn) := (bitsPoly e.u.2 - bitsPoly e.v.2).map (algebraMap ℤ ℝ)

def Eqn.onSet (e : Eqn) (Z : Region) : Prop :=
  ∀ z ∈ Z, e.atPoint z.1 z.2 = 0

def Domain (Z : Region) := ∀ z ∈ Z, z.1 ∈ Set.Ioo (0:ℝ) 1

def Broad (Z : Region) := (Prod.fst '' Z).Infinite

theorem Eqn.affine (e : Eqn) (x y : ℝ) :
    e.atPoint x y = e.A.eval x + y * e.B.eval x := by
  simp only [atPoint,readAt,A,B,val,aeval_def,eval_map,eval₂_sub]
  ring

theorem Eqn.nonzero (e : Eqn) (h : e.u ≠ e.v) : e.A ≠ 0 ∨ e.B ≠ 0 := by
  by_contra! he
  have hf := Polynomial.map_injective (algebraMap ℤ ℝ) (by exact Int.cast_injective)
  apply h
  exact Prod.ext
    (bits_injective (sub_eq_zero.mp (hf (he.1.trans (Polynomial.map_zero _).symm))))
    (bits_injective (sub_eq_zero.mp (hf (he.2.trans (Polynomial.map_zero _).symm))))

theorem Eqn.finite_exceptional (e : Eqn) (h : e.u ≠ e.v) :
    {x : ℝ | ∀ y, e.atPoint x y = 0}.Finite := by
  rcases e.nonzero h with ha|hb
  · refine (finite_setOf_isRoot ha).subset ?_
    intro x hx
    exact IsRoot.def.mpr (by simpa [affine] using hx 0)
  · refine (finite_setOf_isRoot hb).subset ?_
    intro x hx
    apply IsRoot.def.mpr
    have h₀ := hx 0
    have h₁ := hx 1
    rw [affine] at h₀ h₁
    linarith

theorem cross_on_set (hZ : Broad Z) {e f : Eqn} (he : e.onSet Z) (hf : f.onSet Z) :
    e.A*f.B = f.A*e.B := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ hZ
  rintro _ ⟨⟨x,y⟩,hz,rfl⟩
  have hh := he (x,y) hz
  have hk := hf (x,y) hz
  change (e.A*f.B).eval x = (f.A*e.B).eval x
  rw [Eqn.affine] at hh hk
  rw [eval_mul,eval_mul]
  dsimp at hh hk
  rw [eq_neg_of_add_eq_zero_left hh,eq_neg_of_add_eq_zero_left hk]
  ring

theorem at_other (hZ : Broad Z) {e f : Eqn} (he : e.onSet Z) (hf : f.onSet Z)
    {x y y' : ℝ} (hn : e.atPoint x y' ≠ 0) (hz : e.atPoint x y = 0) :
    f.atPoint x y = 0 := by
  have hc := congrArg (eval x) (cross_on_set hZ he hf)
  rw [eval_mul,eval_mul] at hc
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  calc
    _ = e.atPoint x y * f.atPoint x y' := by
      simp only [Eqn.affine]
      linear_combination (y-y')*hc
    _ = 0 := by rw [hz,zero_mul]

end WordComponents
