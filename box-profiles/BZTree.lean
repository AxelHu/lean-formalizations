import BZDrift

/-! # An observable on a finite tree with uniform branching -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

inductive Tree (ι : Type) where
  | tip (x : ℝ)
  | fork (x : ℝ) (kids : ι → Tree ι)

namespace Tree

variable {ι : Type}

def start : Tree ι → ℝ
  | tip x => x
  | fork x _ => x

def onLeaves (P : ℝ → Prop) : Tree ι → Prop
  | tip x => P x
  | fork _ kids => ∀ i, onLeaves P (kids i)

variable [Fintype ι]

def readout (f : ℝ → ℝ) : Tree ι → ℝ
  | tip x => f x
  | fork _ kids => avg fun i => readout f (kids i)

def cost (g : ℝ → (ι → ℝ) → ℝ) : Tree ι → ℝ
  | tip _ => 0
  | fork x kids => g x (fun i => (kids i).start) + avg fun i => cost g (kids i)

variable (T : Tree ι)

theorem readout_mono {f g : ℝ → ℝ} (h : T.onLeaves fun x => f x ≤ g x) :
    T.readout f ≤ T.readout g := by
  induction T with
  | tip x => exact h
  | fork x kids ih =>
    exact avg_mono (fun i => ih i (h i))

theorem readout_add (f g : ℝ → ℝ) :
    T.readout (fun x => f x + g x) = T.readout f + T.readout g := by
  induction T with
  | tip x => rfl
  | fork x kids ih =>
    simp only [readout, ih, avg_add]

theorem readout_sub (f g : ℝ → ℝ) :
    T.readout (fun x => f x - g x) = T.readout f - T.readout g := by
  induction T with
  | tip x => rfl
  | fork x kids ih => simp only [readout, ih, avg_sub]

theorem readout_scale (a : ℝ) (f : ℝ → ℝ) :
    T.readout (fun x => a * f x) = a * T.readout f := by
  induction T with
  | tip x => rfl
  | fork x kids ih => simp only [readout, ih, avg_scale]

variable [Nonempty ι]

theorem readout_const (a : ℝ) : T.readout (fun _ => a) = a := by
  induction T with
  | tip x => rfl
  | fork x kids ih => simp only [readout, ih, avg_const]

end Tree

end BoxRank
