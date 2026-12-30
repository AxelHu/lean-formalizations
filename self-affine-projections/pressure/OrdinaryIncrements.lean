import BlockMarginal
import ExponentialFamily
import ValidWindows

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample
variable {C : Type*} [Fintype C] {p : Law C} {c : C}
  {x r : ℝ} {d j i s k b n l : ℕ}

abbrev Sequence (C : Type*) := ∀ b, Sample.Stream C b → ℂ

def eraseHead (y : Sample.Stream C (b+1)) : Sample.Stream C b := fun i => y i.succ

def inputs (f : Sequence C) (c : C) (y : Sample.Stream C d) (j b : ℕ) :=
  f b (grab c y (j+1-b) b)

def sampleSize (n : ℕ) := 2*(n+1)

def arrange (f : Sequence C) (c : C) (n : ℕ) (y : Sample.Stream C (sampleSize n)) :=
  inputs f c y

def cycle (n : ℕ) := roll (sampleSize n) 1

structure Increments (p : Law C) (x r : ℝ) (f : Sequence C) : Prop where
  zero : ∀ y, f 0 y = 0
  sup : ∀ b y, ‖f b y‖ ≤ x
  decay : ∀ b, l1 (iid p (b+1)) (fun y => f (b+1) y - f b (eraseHead y)) ≤ 2*x*r^(3*(b+1))

omit [Fintype C] in
theorem grab_grab (h : s+b ≤ n) (hn : n ≤ d) (c : C) (y : Sample.Stream C d) :
    grab c (grab c y 0 n) s b = grab c y s b := by
  funext i
  rw [grab, dif_pos (by omega), grab, dif_pos (by dsimp;omega), grab, dif_pos (by omega)]
  simp

omit [Fintype C] in
theorem grab_more (c : C) (y : Sample.Stream C d) (s b : ℕ) :
    eraseHead (grab c y s (b+1)) = grab c y (s+1) b := by
  funext i
  rw [eraseHead, grab, grab]
  have he : s+i.succ.val = s+1+i.val := by simp;omega
  split <;> split
  · apply congrArg y
    exact Fin.ext he
  · omega
  · omega
  · rfl

omit [Fintype C] in
theorem inputs_agree (f : Sequence C) (c : C) (y : Sample.Stream C d) (hn : n ≤ d) :
    agree (weights (inputs f c) y) (weights (inputs f c) (grab c y 0 n)) n := by
  intro j hj b hb
  simp only [weights, inputs, grab_grab (by omega : j+1-b+b ≤ n) hn]

theorem read_mean {N : ℕ} (f : Sequence C) (c : C) (p : Law C) (hk : k < N) (hd : k < d) :
    mean (iid p d) (fun y => piece (weights (inputs f c) y) N 0 k) =
      mean (iid p (k+1)) (fun y => piece (weights (inputs f c) y) (k+1) 0 k) := by
  rw [← prefix_mean p c _ hd]
  apply congrArg (mean _)
  funext y
  exact agree_piece (inputs_agree f c y hd) hk le_rfl k (by omega)

theorem ordinary_same (f : Sequence C) (c : C) (p : Law C) (hk : k ≤ n) :
    meanPiece p (arrange f c) n k = ordinary p (arrange f c) k := by
  refine (read_mean f c p (show k < n+1 by omega)
    (show k < sampleSize n by unfold sampleSize; omega)).trans ?_
  exact (read_mean f c p (show k < k+1 by omega)
    (show k < sampleSize k by unfold sampleSize; omega)).symm

omit [Fintype C] in
theorem roll_inputs (f : Sequence C) (c : C) (y : Sample.Stream C d)
    (hi : i+1 < d) (hb : b ≤ i+1) :
    inputs f c (y ∘ roll d 1) i b = inputs f c y (i+1) b := by
  unfold inputs
  apply congrArg (f b)
  funext j
  rw [grab, grab, dif_pos (by omega), dif_pos (by omega), Function.comp_apply]
  apply congrArg y
  apply Fin.ext
  rw [roll_index _ (by dsimp;omega)]
  dsimp
  omega

end Scan

end FlagRecovery.Pressure
